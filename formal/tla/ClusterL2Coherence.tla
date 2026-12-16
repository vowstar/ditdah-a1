\* SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
\* SPDX-License-Identifier: MIT
------------------------- MODULE ClusterL2Coherence -------------------------
(***************************************************************************)
(* Formal TLA+ protocol model of DitDahA1ClusterL2Bank + 2 private L1D     *)
(* harts + external HomeNode/Probe over 2 cachelines and 2 writable data   *)
(* values (+ initial 0). Models L2 MSHR FSM, Priority-1 external snoops,   *)
(* WriteBack-vs-snoop cancellation/forwarding races, autonomous L2         *)
(* Clean-Invalidate Flush FSM, and per-hart LR/SC reservation atomicity.   *)
(***************************************************************************)

EXTENDS Naturals, FiniteSets

CONSTANTS
  HART,       \* Set of local L1D harts, e.g. {"h0", "h1"}
  ADDR,       \* Set of cachelines sharing 1 L2 set, e.g. {"a0", "a1"}
  VAL,        \* Data domain including 0, e.g. {0, 1, 2}
  WRITE_VAL   \* Writable non-zero values, e.g. {1, 2}

L1States == {"I", "S", "M"}
MshrStates == {"IDLE", "PROBE_L1", "WB_REQ", "WB_WAIT", "DOWN_REQ", "DOWN_WAIT", "COMMIT"}
MshrOps == {"NONE", "READ", "WRITE", "LR", "SC", "FLUSH"}
SnpStates == {"IDLE", "TAG_CHECK", "PROBE_L1", "SEND_RSP"}
SnpOps == {"NONE", "SnpShared", "SnpCleanInvalid"}
FlushStates == {"SCAN", "EVAL", "WAIT_MSHR"}

VARIABLES
  l1State,     \* [HART -> [ADDR -> L1States]]
  l1Data,      \* [HART -> [ADDR -> VAL]]
  l2,          \* 1-set L2 bank entry record
  mshr,        \* L2 bank MSHR record
  snp,         \* Priority-1 external snoop FSM record
  flReq,       \* BOOLEAN: autonomous clean-invalidate flush request
  flState,     \* FlushStates
  flDone,      \* BOOLEAN: flush completion flag
  resValid,    \* [HART -> BOOLEAN] bank LR/SC reservation valid
  resAddr,     \* [HART -> ADDR] bank LR/SC reservation address
  resIntact,   \* [HART -> BOOLEAN] ghost: TRUE iff no conflicting write/evict/flush/inv-snoop since LR
  lrScOk,      \* BOOLEAN: every successful SC observed resIntact[h] = TRUE
  extMem,      \* [ADDR -> VAL] HomeNode/DRAM backing memory
  archMem,     \* [ADDR -> VAL] golden architectural memory
  wbPending,   \* BOOLEAN: WriteBackFull in-flight to HomeNode awaiting WriteResp
  wbLine,      \* record [addr, data, dirty] of in-flight WB to HomeNode
  downPending  \* BOOLEAN: ReadShared/ReadUnique in-flight to HomeNode

vars == <<
  l1State, l1Data, l2, mshr, snp, flReq, flState, flDone,
  resValid, resAddr, resIntact, lrScOk, extMem, archMem,
  wbPending, wbLine, downPending
>>

-----------------------------------------------------------------------------
(* Defaults & Helper Predicates *)

DefaultHart == CHOOSE h \in HART : TRUE
DefaultAddr == CHOOSE a \in ADDR : TRUE

EmptyL2 == [
  valid |-> FALSE, addr |-> DefaultAddr, dirty |-> FALSE,
  l1Dirty |-> FALSE, l1Owner |-> DefaultHart, sharers |-> {}, data |-> 0
]

IdleMshr == [
  state |-> "IDLE", op |-> "NONE", hart |-> DefaultHart, addr |-> DefaultAddr,
  wrVal |-> 0, data |-> 0, dirty |-> FALSE,
  victimDirty |-> FALSE, victimAddr |-> DefaultAddr, victimData |-> 0,
  probeNeed |-> {}, probeInv |-> FALSE, probeAddr |-> DefaultAddr,
  afterWb |-> "IDLE", scOk |-> FALSE, snpInv |-> FALSE
]

IdleSnp == [
  state |-> "IDLE", op |-> "NONE", addr |-> DefaultAddr, inv |-> FALSE,
  hit |-> FALSE, wasDirty |-> FALSE, data |-> 0,
  probeNeed |-> {}, needL2Write |-> FALSE
]

EmptyWbLine == [addr |-> DefaultAddr, data |-> 0, dirty |-> FALSE]

\* Clear reservations matching address a (canonicalizing dead resAddr/resIntact)
ClearResOnAddr(rv, a) ==
  [h \in HART |-> IF resAddr[h] = a THEN FALSE ELSE rv[h]]

ClearAddrOnAddr(ra, rv, a) ==
  [h \in HART |-> IF ~rv[h] \/ ra[h] = a THEN DefaultAddr ELSE ra[h]]

ClearIntactOnAddr(ri, rv, a) ==
  [h \in HART |-> IF ~rv[h] \/ resAddr[h] = a THEN FALSE ELSE ri[h]]

\* True when no dirty copy of address a exists anywhere in cluster/WB/snoop
NoDirtyInCluster(a) ==
  /\ \A h \in HART : l1State[h][a] # "M"
  /\ ~(l2.valid /\ l2.addr = a /\ (l2.dirty \/ l2.l1Dirty))
  /\ ~(mshr.state # "IDLE" /\ mshr.victimDirty /\ mshr.victimAddr = a)
  /\ ~(mshr.state # "IDLE" /\ mshr.dirty /\ mshr.addr = a)
  /\ ~(wbPending /\ wbLine.dirty /\ wbLine.addr = a)
  /\ ~(snp.state # "IDLE" /\ snp.wasDirty /\ snp.addr = a)

\* True when cluster holds no valid or in-flight copy of a
ClusterHasNoCopy(a) ==
  /\ \A h \in HART : l1State[h][a] = "I"
  /\ ~(l2.valid /\ l2.addr = a)
  /\ ~(mshr.state # "IDLE" /\ (mshr.addr = a \/ mshr.victimAddr = a))
  /\ ~(snp.state # "IDLE" /\ snp.addr = a)
  /\ ~(wbPending /\ wbLine.addr = a)

\* Matches DitDahA1ClusterL2Bank snpMshrConflict: blocks ONLY on PROBE_L1 / COMMIT
SnpMshrConflict(a) ==
  /\ mshr.state \in {"PROBE_L1", "COMMIT"}
  /\ \/ mshr.addr = a
     \/ (mshr.victimDirty /\ mshr.victimAddr = a)
     \/ (mshr.state = "PROBE_L1" /\ mshr.probeAddr = a)

BankQuiesced ==
  /\ mshr.state = "IDLE"
  /\ snp.state = "IDLE"
  /\ ~wbPending
  /\ ~downPending

-----------------------------------------------------------------------------
(* Initial State *)

Init ==
  /\ l1State     = [h \in HART |-> [a \in ADDR |-> "I"]]
  /\ l1Data      = [h \in HART |-> [a \in ADDR |-> 0]]
  /\ l2          = EmptyL2
  /\ mshr        = IdleMshr
  /\ snp         = IdleSnp
  /\ flReq       = FALSE
  /\ flState     = "SCAN"
  /\ flDone      = FALSE
  /\ resValid    = [h \in HART |-> FALSE]
  /\ resAddr     = [h \in HART |-> DefaultAddr]
  /\ resIntact   = [h \in HART |-> FALSE]
  /\ lrScOk      = TRUE
  /\ extMem      = [a \in ADDR |-> 0]
  /\ archMem     = [a \in ADDR |-> 0]
  /\ wbPending   = FALSE
  /\ wbLine      = EmptyWbLine
  /\ downPending = FALSE

-----------------------------------------------------------------------------
(* 1. Local L1D Store Hit (Hart already holds M) *)

L1LocalStore(h, a, v) ==
  /\ ~flReq
  /\ mshr.state = "IDLE"
  /\ snp.state = "IDLE"
  /\ l1State[h][a] = "M"
  /\ l1Data[h][a] # v
  /\ l1Data'    = [l1Data EXCEPT ![h][a] = v]
  /\ archMem'   = [archMem EXCEPT ![a] = v]
  /\ resValid'  = ClearResOnAddr(resValid, a)
  /\ resAddr'   = ClearAddrOnAddr(resAddr, resValid, a)
  /\ resIntact' = ClearIntactOnAddr(resIntact, resValid, a)
  /\ UNCHANGED <<l1State, l2, mshr, snp, flReq, flState, flDone,
                 lrScOk, extMem, wbPending, wbLine, downPending>>

-----------------------------------------------------------------------------
(* 2. Upstream L1D -> L2 Bank Requests (READ, WRITE, LR, SC) *)

\* Allocate MSHR for an upstream request (blocked when flReq=TRUE or snp/mshr active)
AcceptUpReq(h, op, a, v) ==
  /\ op \in {"READ", "WRITE", "LR", "SC"}
  /\ ~flReq
  /\ mshr.state = "IDLE"
  /\ snp.state = "IDLE"
  /\ ~wbPending /\ ~downPending
  /\ (op \in {"READ", "LR"} => l1State[h][a] = "I")
  /\ (op = "WRITE" => l1State[h][a] # "M")
  /\ (op \in {"READ", "LR"} => v = 0)
  /\ LET hit == l2.valid /\ (l2.addr = a)
         evict == l2.valid /\ (l2.addr # a)
         isWrite == op \in {"WRITE", "SC"}
         scOkNow == (op = "SC") /\ resValid[h] /\ (resAddr[h] = a)
     IN \* Case A: Failed SC completes immediately & clears hart reservation
        IF op = "SC" /\ ~scOkNow THEN
          /\ resValid'  = [resValid  EXCEPT ![h] = FALSE]
          /\ resAddr'   = [resAddr   EXCEPT ![h] = DefaultAddr]
          /\ resIntact' = [resIntact EXCEPT ![h] = FALSE]
          /\ UNCHANGED <<l1State, l1Data, l2, mshr, snp, flReq, flState, flDone,
                         lrScOk, extMem, archMem, wbPending, wbLine, downPending>>
        \* Case B: L2 Hit
        ELSE IF hit THEN
          LET otherSh == l2.sharers \ {h}
              l1DirtyPeer == l2.l1Dirty /\ (l2.l1Owner # h)
              pNeed == IF isWrite THEN (otherSh \cup (IF l2.l1Dirty THEN {l2.l1Owner} ELSE {}))
                       ELSE (IF l1DirtyPeer THEN {l2.l1Owner} ELSE {})
              pInv == isWrite
          IN /\ mshr' = [IdleMshr EXCEPT
                  !.state = IF pNeed # {} THEN "PROBE_L1" ELSE "COMMIT",
                  !.op = op, !.hart = h, !.addr = a, !.wrVal = v,
                  !.data = l2.data, !.dirty = l2.dirty,
                  !.probeNeed = pNeed, !.probeInv = pInv, !.probeAddr = a,
                  !.afterWb = "COMMIT", !.scOk = scOkNow]
             /\ UNCHANGED <<l1State, l1Data, l2, snp, flReq, flState, flDone,
                            resValid, resAddr, resIntact, lrScOk, extMem, archMem,
                            wbPending, wbLine, downPending>>
        \* Case C: L2 Miss with Victim Eviction
        ELSE IF evict THEN
          LET vAllSh == l2.sharers \cup (IF l2.l1Dirty THEN {l2.l1Owner} ELSE {})
              vNeedWb == l2.dirty \/ l2.l1Dirty
              nextSt == IF vAllSh # {} THEN "PROBE_L1"
                        ELSE IF vNeedWb THEN "WB_REQ"
                        ELSE "DOWN_REQ"
          IN \* Victim eviction clears validBits and matching reservations immediately
             /\ l2' = EmptyL2
             /\ resValid'  = ClearResOnAddr(resValid, l2.addr)
             /\ resAddr'   = ClearAddrOnAddr(resAddr, resValid, l2.addr)
             /\ resIntact' = ClearIntactOnAddr(resIntact, resValid, l2.addr)
             /\ mshr' = [IdleMshr EXCEPT
                  !.state = nextSt, !.op = op, !.hart = h, !.addr = a, !.wrVal = v,
                  !.victimDirty = vNeedWb,
                  !.victimAddr = IF vNeedWb THEN l2.addr ELSE DefaultAddr,
                  !.victimData = IF vNeedWb THEN l2.data ELSE 0,
                  !.probeNeed = vAllSh, !.probeInv = TRUE, !.probeAddr = l2.addr,
                  !.afterWb = "DOWN_REQ", !.scOk = scOkNow]
             /\ UNCHANGED <<l1State, l1Data, snp, flReq, flState, flDone,
                            lrScOk, extMem, archMem, wbPending, wbLine, downPending>>
        \* Case D: L2 Clean Miss (empty L2)
        ELSE
          /\ mshr' = [IdleMshr EXCEPT
               !.state = "DOWN_REQ", !.op = op, !.hart = h, !.addr = a, !.wrVal = v,
               !.afterWb = "COMMIT", !.scOk = scOkNow]
          /\ UNCHANGED <<l1State, l1Data, l2, snp, flReq, flState, flDone,
                         resValid, resAddr, resIntact, lrScOk, extMem, archMem,
                         wbPending, wbLine, downPending>>

-----------------------------------------------------------------------------
(* 3. MSHR Progression: PROBE_L1 -> WB_REQ -> WB_WAIT -> DOWN_REQ -> DOWN_WAIT -> COMMIT *)

\* MSHR probes local L1D harts (merging dirty L1 data into victimData or data)
MshrProbeL1(h) ==
  /\ mshr.state = "PROBE_L1"
  /\ h \in mshr.probeNeed
  /\ LET a == mshr.probeAddr
         rem == mshr.probeNeed \ {h}
         wasL1M == l1State[h][a] = "M"
         gotData == l1Data[h][a]
         isVictimProbe == mshr.op = "FLUSH" \/ (mshr.probeAddr # mshr.addr)
         newVData == IF isVictimProbe /\ wasL1M THEN gotData ELSE mshr.victimData
         newMData == IF ~isVictimProbe /\ wasL1M THEN gotData ELSE mshr.data
         newVDirty == mshr.victimDirty \/ (isVictimProbe /\ wasL1M)
         newMDirty == mshr.dirty \/ (~isVictimProbe /\ wasL1M)
         nextSt ==
           IF rem # {} THEN "PROBE_L1"
           ELSE IF newVDirty THEN "WB_REQ"
           ELSE mshr.afterWb
     IN /\ l1State' = [l1State EXCEPT ![h][a] = IF mshr.probeInv THEN "I" ELSE IF wasL1M THEN "S" ELSE @]
        /\ l1Data'  = [l1Data  EXCEPT ![h][a] = IF mshr.probeInv THEN 0 ELSE @]
        /\ l2' = IF l2.valid /\ l2.addr = a THEN
                   [l2 EXCEPT
                     !.dirty = IF wasL1M THEN TRUE ELSE @,
                     !.data  = IF wasL1M THEN gotData ELSE @,
                     !.l1Dirty = IF l2.l1Owner = h THEN FALSE ELSE @,
                     !.l1Owner = IF l2.l1Owner = h THEN DefaultHart ELSE @,
                     !.sharers = IF mshr.probeInv THEN (@ \ {h}) ELSE (@ \cup IF wasL1M THEN {h} ELSE {})]
                 ELSE l2
        /\ mshr' = [mshr EXCEPT
             !.probeNeed = rem,
             !.probeAddr = IF rem = {} THEN DefaultAddr ELSE @,
             !.victimData = IF newVDirty THEN newVData ELSE 0,
             !.victimAddr = IF newVDirty THEN @ ELSE DefaultAddr,
             !.victimDirty = newVDirty,
             !.data = newMData,
             !.dirty = newMDirty,
             !.state = nextSt]
  /\ UNCHANGED <<snp, flReq, flState, flDone, resValid, resAddr, resIntact,
                 lrScOk, extMem, archMem, wbPending, wbLine, downPending>>

\* MSHR issues WriteBackFull for dirty victim / flush line to HomeNode
MshrSendWbReq ==
  /\ mshr.state = "WB_REQ"
  /\ ~wbPending
  /\ wbPending' = TRUE
  /\ wbLine'    = [addr |-> mshr.victimAddr, data |-> mshr.victimData, dirty |-> mshr.victimDirty]
  /\ mshr'      = [mshr EXCEPT !.state = "WB_WAIT"]
  /\ UNCHANGED <<l1State, l1Data, l2, snp, flReq, flState, flDone,
                 resValid, resAddr, resIntact, lrScOk, extMem, archMem, downPending>>

\* HomeNode commits WriteBackFull and returns WriteResp (if not superseded by snoop)
HomeNodeCompleteWb ==
  /\ wbPending
  /\ mshr.state = "WB_WAIT"
  /\ snp.state = "IDLE"
  /\ wbPending' = FALSE
  /\ wbLine'    = EmptyWbLine
  /\ extMem'    = IF mshr.victimDirty /\ wbLine.dirty
                  THEN [extMem EXCEPT ![wbLine.addr] = wbLine.data]
                  ELSE extMem
  /\ mshr'      = IF mshr.afterWb = "IDLE" THEN IdleMshr
                  ELSE [mshr EXCEPT !.victimDirty = FALSE, !.victimAddr = DefaultAddr, !.victimData = 0, !.state = mshr.afterWb]
  /\ UNCHANGED <<l1State, l1Data, l2, snp, flReq, flState, flDone,
                 resValid, resAddr, resIntact, lrScOk, archMem, downPending>>

\* MSHR issues ReadShared/ReadUnique to HomeNode
MshrSendDownReq ==
  /\ mshr.state = "DOWN_REQ"
  /\ ~downPending
  /\ downPending' = TRUE
  /\ mshr'        = [mshr EXCEPT !.state = "DOWN_WAIT"]
  /\ UNCHANGED <<l1State, l1Data, l2, snp, flReq, flState, flDone,
                 resValid, resAddr, resIntact, lrScOk, extMem, archMem,
                 wbPending, wbLine>>

\* HomeNode responds with CompData from extMem
HomeNodeCompleteDown ==
  /\ downPending
  /\ mshr.state = "DOWN_WAIT"
  /\ snp.state = "IDLE"
  /\ downPending' = FALSE
  /\ mshr' = [mshr EXCEPT !.data = extMem[mshr.addr], !.dirty = FALSE,
                          !.snpInv = FALSE, !.state = "COMMIT"]
  /\ UNCHANGED <<l1State, l1Data, l2, snp, flReq, flState, flDone,
                 resValid, resAddr, resIntact, lrScOk, extMem, archMem,
                 wbPending, wbLine>>

\* MSHR COMMIT: install L2 & L1D state, handle LR/SC atomicity & reservation updates
MshrCommit ==
  /\ mshr.state = "COMMIT"
  /\ snp.state = "IDLE"
  /\ LET h == mshr.hart
         a == mshr.addr
         op == mshr.op
         scPass == (op = "SC") /\ mshr.scOk /\ ~mshr.snpInv /\ resValid[h] /\ (resAddr[h] = a)
     IN \* Case 1: READ or LR
        IF op \in {"READ", "LR"} THEN
          /\ l1State' = [l1State EXCEPT ![h][a] = "S"]
          /\ l1Data'  = [l1Data  EXCEPT ![h][a] = mshr.data]
          /\ l2'      = [valid |-> TRUE, addr |-> a, dirty |-> mshr.dirty,
                         l1Dirty |-> FALSE, l1Owner |-> DefaultHart,
                         sharers |-> (IF l2.valid /\ l2.addr = a THEN l2.sharers ELSE {}) \cup {h},
                         data |-> mshr.data]
          /\ resValid'  = IF op = "LR" THEN [resValid EXCEPT ![h] = TRUE] ELSE resValid
          /\ resAddr'   = IF op = "LR" THEN [resAddr  EXCEPT ![h] = a]    ELSE resAddr
          /\ resIntact' = IF op = "LR" THEN [resIntact EXCEPT ![h] = TRUE] ELSE resIntact
          /\ mshr'      = IdleMshr
          /\ UNCHANGED <<lrScOk, archMem>>
        \* Case 2: WRITE or Successful SC
        ELSE IF op = "WRITE" \/ scPass THEN
          /\ lrScOk'    = (lrScOk /\ (op = "WRITE" \/ resIntact[h]))
          /\ l1State'   = [l1State EXCEPT ![h][a] = "M"]
          /\ l1Data'    = [l1Data  EXCEPT ![h][a] = mshr.wrVal]
          /\ archMem'   = [archMem EXCEPT ![a] = mshr.wrVal]
          /\ l2'        = [valid |-> TRUE, addr |-> a, dirty |-> TRUE,
                           l1Dirty |-> TRUE, l1Owner |-> h,
                           sharers |-> {h}, data |-> mshr.wrVal]
          /\ resValid'  = ClearResOnAddr([resValid EXCEPT ![h] = FALSE], a)
          /\ resAddr'   = ClearAddrOnAddr([resAddr EXCEPT ![h] = DefaultAddr], [resValid EXCEPT ![h] = FALSE], a)
          /\ resIntact' = ClearIntactOnAddr([resIntact EXCEPT ![h] = FALSE], [resValid EXCEPT ![h] = FALSE], a)
          /\ mshr'      = IdleMshr
        \* Case 3: SC invalidated in-flight (fails cleanly without writing)
        ELSE
          /\ resValid'  = [resValid  EXCEPT ![h] = FALSE]
          /\ resAddr'   = [resAddr   EXCEPT ![h] = DefaultAddr]
          /\ resIntact' = [resIntact EXCEPT ![h] = FALSE]
          /\ mshr'     = IdleMshr
          /\ UNCHANGED <<l1State, l1Data, l2, lrScOk, archMem>>
  /\ UNCHANGED <<snp, flReq, flState, flDone, extMem, wbPending, wbLine, downPending>>

-----------------------------------------------------------------------------
(* 4. Priority-1 External Snoop FSM (Preempts WB/Flush; Races with WB_REQ/WB_WAIT) *)

\* External HomeNode injects a Priority-1 snoop (SnpShared or SnpCleanInvalid)
AcceptExtSnoop(op, a) ==
  /\ op \in {"SnpShared", "SnpCleanInvalid"}
  /\ snp.state = "IDLE"
  /\ flState # "EVAL"
  /\ ~SnpMshrConflict(a)
  /\ snp' = [IdleSnp EXCEPT !.state = "TAG_CHECK", !.op = op, !.addr = a,
                            !.inv = (op = "SnpCleanInvalid")]
  /\ UNCHANGED <<l1State, l1Data, l2, mshr, flReq, flState, flDone,
                 resValid, resAddr, resIntact, lrScOk, extMem, archMem,
                 wbPending, wbLine, downPending>>

\* Snoop Tag Check: handles L2 hit, WB-in-flight race (wbHitVec), and reservation invalidation
SnpTagCheck ==
  /\ snp.state = "TAG_CHECK"
  /\ LET a == snp.addr
         sHit == l2.valid /\ (l2.addr = a)
         \* Matching DitDahA1ClusterL2Bank wbHitVec (mState in {WB_REQ, WB_WAIT} with dirty victim)
         wbHit == (mshr.state \in {"WB_REQ", "WB_WAIT"}) /\ mshr.victimDirty /\ (mshr.victimAddr = a)
         wbCanCancel == wbHit /\ (mshr.state = "WB_REQ")
         pMask == IF sHit THEN
                    IF snp.inv THEN (l2.sharers \cup (IF l2.l1Dirty THEN {l2.l1Owner} ELSE {}))
                    ELSE (IF l2.l1Dirty THEN {l2.l1Owner} ELSE {})
                  ELSE {}
         \* Invalidate reservations & in-flight SC on invalidating snoop
         newResV == IF snp.inv THEN ClearResOnAddr(resValid, a) ELSE resValid
         newResA == IF snp.inv THEN ClearAddrOnAddr(resAddr, resValid, a) ELSE resAddr
         newResI == IF snp.inv THEN ClearIntactOnAddr(resIntact, resValid, a) ELSE resIntact
         mInvHit == snp.inv /\ (mshr.state \in {"DOWN_REQ", "DOWN_WAIT"}) /\ (mshr.addr = a)
     IN /\ resValid'  = newResV
        /\ resAddr'   = newResA
        /\ resIntact' = newResI
        \* Branch A: WriteBack vs Snoop Race! Snoop grabs dirty data directly from MSHR!
        /\ IF wbHit THEN
             /\ snp' = [snp EXCEPT !.hit = TRUE, !.wasDirty = TRUE,
                                   !.data = mshr.victimData, !.state = "SEND_RSP"]
             /\ mshr' = IF wbCanCancel /\ mshr.afterWb = "IDLE" THEN IdleMshr
                        ELSE [mshr EXCEPT
                          !.victimDirty = FALSE,
                          !.victimAddr = DefaultAddr,
                          !.victimData = 0,
                          !.state = IF wbCanCancel THEN mshr.afterWb ELSE @,
                          !.snpInv = IF mInvHit THEN TRUE ELSE @]
             /\ l2' = IF sHit THEN EmptyL2 ELSE l2
           \* Branch B: L2 Tag Miss
           ELSE IF ~sHit THEN
             /\ snp' = [snp EXCEPT !.hit = FALSE, !.wasDirty = FALSE, !.state = "SEND_RSP"]
             /\ mshr' = IF mInvHit THEN [mshr EXCEPT !.snpInv = TRUE] ELSE mshr
             /\ UNCHANGED l2
           \* Branch C: L2 Tag Hit
           ELSE
             /\ l2' = IF snp.inv THEN EmptyL2
                      ELSE [l2 EXCEPT !.dirty = FALSE, !.l1Dirty = FALSE, !.l1Owner = DefaultHart]
             /\ snp' = [snp EXCEPT
                  !.hit = TRUE,
                  !.wasDirty = l2.dirty \/ l2.l1Dirty,
                  !.data = l2.data,
                  !.probeNeed = pMask,
                  !.needL2Write = (~snp.inv) /\ l2.l1Dirty,
                  !.state = IF pMask # {} THEN "PROBE_L1" ELSE "SEND_RSP"]
             /\ mshr' = IF mInvHit THEN [mshr EXCEPT !.snpInv = TRUE] ELSE mshr
  /\ UNCHANGED <<l1State, l1Data, flReq, flState, flDone, lrScOk,
                 extMem, archMem, wbPending, wbLine, downPending>>

\* Snoop probes local L1D harts
SnpProbeL1(h) ==
  /\ snp.state = "PROBE_L1"
  /\ h \in snp.probeNeed
  /\ LET a == snp.addr
         rem == snp.probeNeed \ {h}
         wasL1M == l1State[h][a] = "M"
         gotData == l1Data[h][a]
         newData == IF wasL1M THEN gotData ELSE snp.data
         newDirty == snp.wasDirty \/ wasL1M
     IN /\ l1State' = [l1State EXCEPT ![h][a] = IF snp.inv THEN "I" ELSE IF wasL1M THEN "S" ELSE @]
        /\ l1Data'  = [l1Data  EXCEPT ![h][a] = IF snp.inv THEN 0 ELSE @]
        /\ l2' = IF (~snp.inv) /\ l2.valid /\ (l2.addr = a) /\ wasL1M
                 THEN [l2 EXCEPT !.data = gotData, !.sharers = @ \cup {h}]
                 ELSE l2
        /\ snp' = [snp EXCEPT
             !.probeNeed = rem, !.data = newData, !.wasDirty = newDirty,
             !.state = IF rem = {} THEN "SEND_RSP" ELSE "PROBE_L1"]
  /\ UNCHANGED <<mshr, flReq, flState, flDone, resValid, resAddr, resIntact,
                 lrScOk, extMem, archMem, wbPending, wbLine, downPending>>

\* Snoop completes: if dirty, writes back to HomeNode/extMem and returns to IDLE
SnpSendRsp ==
  /\ snp.state = "SEND_RSP"
  /\ extMem' = IF snp.hit /\ snp.wasDirty
               THEN [extMem EXCEPT ![snp.addr] = snp.data]
               ELSE extMem
  /\ snp' = IdleSnp
  /\ UNCHANGED <<l1State, l1Data, l2, mshr, flReq, flState, flDone,
                 resValid, resAddr, resIntact, lrScOk, archMem,
                 wbPending, wbLine, downPending>>

-----------------------------------------------------------------------------
(* 5. Autonomous L2 Clean-Invalidate Flush FSM (DitDahA1ClusterL2Bank) *)

\* Power controller asserts flushReq
AssertFlushReq ==
  /\ ~flReq
  /\ flReq'   = TRUE
  /\ flState' = "SCAN"
  /\ flDone'  = FALSE
  /\ UNCHANGED <<l1State, l1Data, l2, mshr, snp, resValid, resAddr, resIntact,
                 lrScOk, extMem, archMem, wbPending, wbLine, downPending>>

\* Power controller deasserts flushReq after flush completes
DeassertFlushReq ==
  /\ flReq
  /\ flDone
  /\ flState = "SCAN"
  /\ BankQuiesced
  /\ flReq'   = FALSE
  /\ flState' = "SCAN"
  /\ flDone'  = FALSE
  /\ UNCHANGED <<l1State, l1Data, l2, mshr, snp, resValid, resAddr, resIntact,
                 lrScOk, extMem, archMem, wbPending, wbLine, downPending>>

\* Flush SCAN: when bank quiesced, mark flDone if empty else enter EVAL
FlushScan ==
  /\ flReq
  /\ flState = "SCAN"
  /\ ~flDone
  /\ BankQuiesced
  /\ IF ~l2.valid THEN
       /\ flDone' = TRUE
       /\ UNCHANGED flState
     ELSE
       /\ flState' = "EVAL"
       /\ UNCHANGED flDone
  /\ UNCHANGED <<l1State, l1Data, l2, mshr, snp, flReq, resValid, resAddr,
                 resIntact, lrScOk, extMem, archMem, wbPending, wbLine, downPending>>

\* Flush EVAL: clears L2 validBits & reservations, launches synthetic flush MSHR if dirty/shared
FlushEval ==
  /\ flReq
  /\ flState = "EVAL"
  /\ LET a == l2.addr
         allSh == l2.sharers \cup (IF l2.l1Dirty THEN {l2.l1Owner} ELSE {})
         needWb == l2.dirty \/ l2.l1Dirty
     IN IF l2.valid THEN
          /\ l2' = EmptyL2
          /\ resValid'  = ClearResOnAddr(resValid, a)
          /\ resAddr'   = ClearAddrOnAddr(resAddr, resValid, a)
          /\ resIntact' = ClearIntactOnAddr(resIntact, resValid, a)
          /\ IF needWb \/ (allSh # {}) THEN
               /\ mshr' = [IdleMshr EXCEPT
                    !.state = IF allSh # {} THEN "PROBE_L1" ELSE "WB_REQ",
                    !.op = "FLUSH", !.addr = a,
                    !.victimDirty = needWb,
                    !.victimAddr = IF needWb THEN a ELSE DefaultAddr,
                    !.victimData = IF needWb THEN l2.data ELSE 0,
                    !.probeNeed = allSh, !.probeInv = TRUE, !.probeAddr = a,
                    !.afterWb = "IDLE"]
               /\ flState' = "WAIT_MSHR"
             ELSE
               /\ flState' = "SCAN"
               /\ UNCHANGED mshr
        ELSE
          /\ flState' = "SCAN"
          /\ UNCHANGED <<l2, mshr, resValid, resAddr, resIntact>>
  /\ UNCHANGED <<l1State, l1Data, snp, flReq, flDone, lrScOk,
                 extMem, archMem, wbPending, wbLine, downPending>>

\* Flush WAIT_MSHR: returns to SCAN once flush MSHR completes
FlushWaitMshr ==
  /\ flReq
  /\ flState = "WAIT_MSHR"
  /\ mshr.state = "IDLE"
  /\ ~wbPending
  /\ flState' = "SCAN"
  /\ UNCHANGED <<l1State, l1Data, l2, mshr, snp, flReq, flDone,
                 resValid, resAddr, resIntact, lrScOk, extMem, archMem,
                 wbPending, wbLine, downPending>>

-----------------------------------------------------------------------------
(* 6. External Peer / DMA Write When Cluster Holds No Copy *)

ExtPeerWrite(a, v) ==
  /\ ClusterHasNoCopy(a)
  /\ extMem[a] # v
  /\ extMem'    = [extMem EXCEPT ![a] = v]
  /\ archMem'   = [archMem EXCEPT ![a] = v]
  /\ resValid'  = ClearResOnAddr(resValid, a)
  /\ resAddr'   = ClearAddrOnAddr(resAddr, resValid, a)
  /\ resIntact' = ClearIntactOnAddr(resIntact, resValid, a)
  /\ UNCHANGED <<l1State, l1Data, l2, mshr, snp, flReq, flState, flDone,
                 lrScOk, wbPending, wbLine, downPending>>

-----------------------------------------------------------------------------
(* Next-State Relation & Fairness *)

Next ==
  \/ \E h \in HART, a \in ADDR, v \in WRITE_VAL : L1LocalStore(h, a, v)
  \/ \E h \in HART, op \in {"READ", "LR"}, a \in ADDR : AcceptUpReq(h, op, a, 0)
  \/ \E h \in HART, op \in {"WRITE", "SC"}, a \in ADDR, v \in WRITE_VAL : AcceptUpReq(h, op, a, v)
  \/ \E h \in HART : MshrProbeL1(h)
  \/ MshrSendWbReq
  \/ HomeNodeCompleteWb
  \/ MshrSendDownReq
  \/ HomeNodeCompleteDown
  \/ MshrCommit
  \/ \E op \in {"SnpShared", "SnpCleanInvalid"}, a \in ADDR : AcceptExtSnoop(op, a)
  \/ SnpTagCheck
  \/ \E h \in HART : SnpProbeL1(h)
  \/ SnpSendRsp
  \/ AssertFlushReq
  \/ DeassertFlushReq
  \/ FlushScan
  \/ FlushEval
  \/ FlushWaitMshr
  \/ \E a \in ADDR, v \in WRITE_VAL : ExtPeerWrite(a, v)

Fairness ==
  /\ \A h \in HART : WF_vars(MshrProbeL1(h))
  /\ WF_vars(MshrSendWbReq)
  /\ SF_vars(HomeNodeCompleteWb)
  /\ WF_vars(MshrSendDownReq)
  /\ SF_vars(HomeNodeCompleteDown)
  /\ SF_vars(MshrCommit)
  /\ WF_vars(SnpTagCheck)
  /\ \A h \in HART : WF_vars(SnpProbeL1(h))
  /\ WF_vars(SnpSendRsp)
  /\ SF_vars(FlushScan)
  /\ WF_vars(FlushEval)
  /\ WF_vars(FlushWaitMshr)

Spec == Init /\ [][Next]_vars /\ Fairness

-----------------------------------------------------------------------------
(* Safety & Liveness Properties *)

TypeOK ==
  /\ l1State   \in [HART -> [ADDR -> L1States]]
  /\ l1Data    \in [HART -> [ADDR -> VAL]]
  /\ l2.valid  \in BOOLEAN
  /\ l2.sharers \subseteq HART
  /\ mshr.state \in MshrStates
  /\ mshr.op    \in MshrOps
  /\ snp.state  \in SnpStates
  /\ snp.op     \in SnpOps
  /\ flReq      \in BOOLEAN
  /\ flState    \in FlushStates
  /\ flDone     \in BOOLEAN
  /\ resValid   \in [HART -> BOOLEAN]
  /\ resAddr    \in [HART -> ADDR]
  /\ resIntact  \in [HART -> BOOLEAN]
  /\ lrScOk     \in BOOLEAN
  /\ extMem     \in [ADDR -> VAL]
  /\ archMem    \in [ADDR -> VAL]

\* Single-Writer Multiple-Reader across private L1D caches
SWMR ==
  \A a \in ADDR :
    \A h1, h2 \in HART :
      (h1 # h2 /\ l1State[h1][a] = "M") => l1State[h2][a] = "I"

\* Every valid L1D copy, clean/owned L2 copy, and clean backing memory matches archMem
DataConsistency ==
  /\ \A h \in HART, a \in ADDR :
       l1State[h][a] # "I" => l1Data[h][a] = archMem[a]
  /\ (l2.valid /\ ~l2.l1Dirty /\ ~(snp.state = "PROBE_L1" /\ snp.needL2Write /\ snp.addr = l2.addr)) =>
       l2.data = archMem[l2.addr]
  /\ \A a \in ADDR : NoDirtyInCluster(a) => extMem[a] = archMem[a]

\* Autonomous L2 flush completion guarantees zero dirty lines remain and DRAM == archMem
FlushPreservesDirtyData ==
  flDone =>
    /\ ~l2.valid
    /\ \A h \in HART, a \in ADDR : l1State[h][a] # "M"
    /\ \A a \in ADDR : extMem[a] = archMem[a]

\* LR/SC atomicity: no SC ever succeeds after a conflicting write, eviction, flush, or inv-snoop
LrScAtomicity == lrScOk

\* Liveness: active MSHRs, external snoops, and flush requests always complete
NoStuckOp ==
  /\ [](mshr.state # "IDLE" => <>(mshr.state = "IDLE"))
  /\ [](snp.state # "IDLE" => <>(snp.state = "IDLE"))
  /\ [](flReq => <>(flDone \/ ~flReq))

=============================================================================
