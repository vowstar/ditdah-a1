\* SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
\* SPDX-License-Identifier: MIT
---------------------------- MODULE ChiCoherence ----------------------------
(***************************************************************************)
(* Formal TLA+ protocol model of the DitDah-A1 AMBA 5 CHI Issue E fabric:  *)
(* 2 RN-F nodes + 1 RN-I (DMA) + 1 HN-F (1-set directory w/ back-inval) +  *)
(* 1 SN-F over 2 cachelines and 2 writable data values (+ initial 0).      *)
(* Models MOESI states (I/SC/UC/UD/SD), DCT (SnpSharedFwd / SnpUniqueFwd), *)
(* DMT (SN-F -> RN-F direct CompData + CompAck), bounded L-Credit queues   *)
(* (REQ, SNP, RSP, DAT), WriteBack cancellation on snoop race, and         *)
(* SYSCOREQ/SYSCOACK disconnect/reconnect with concurrent RN-I DMA.        *)
(***************************************************************************)

EXTENDS Naturals, Sequences, FiniteSets

CONSTANTS
  RNF,          \* Set of RN-F node IDs, e.g. {"r0", "r1"}
  ADDR,         \* Set of cacheline addresses, e.g. {"a0", "a1"}
  VAL,          \* Data domain including initial 0, e.g. {0, 1, 2}
  WRITE_VAL,    \* Writable non-zero values, e.g. {1, 2}
  MaxCredit     \* Per-channel L-Credit queue bound

RNI == "dma"
HNF == "hnf"
SNF == "snf"

CacheStates == {"I", "SC", "UC", "UD", "SD"}
RnfOps == {"NONE", "ReadShared", "ReadUnique", "MakeUnique", "WriteBackFull", "Evict"}
RniOps == {"NONE", "ReadNoSnp", "WriteNoSnpFull"}
PocStates == {
  "IDLE", "LOOKUP", "SNP_WAIT", "MEM_RD_WAIT",
  "WAIT_RN_DAT", "MEM_WR_WAIT", "WAIT_ACK"
}

VARIABLES
  rnfState,     \* [RNF -> [ADDR -> CacheStates]]
  rnfData,      \* [RNF -> [ADDR -> VAL]]
  rnfTxn,       \* [RNF -> record]
  rniTxn,       \* record
  dir,          \* 1-set directory record shared across ADDR (exercises back-invalidation)
  poc,          \* HN-F PoC tracker record
  snfMem,       \* [ADDR -> VAL] backing memory at SN-F
  archMem,      \* [ADDR -> VAL] golden architectural memory
  lastReadOk,   \* BOOLEAN: every completed read returned latest architectural value
  syscoReq,     \* [RNF -> BOOLEAN]
  syscoAck,     \* [RNF -> BOOLEAN]
  hnSyscoAck,   \* BOOLEAN
  reqQ,         \* Bounded REQ channel queue (RN-F / RN-I -> HN-F)
  snpQ,         \* Bounded SNP channel queue (HN-F -> RN-F)
  rspQ,         \* Bounded RSP channel queue (HN-F <-> RN-F / RN-I)
  datQ,         \* Bounded DAT channel queue (peer DCT, DMT SN-F->RN, RN<->HN-F)
  memReqQ       \* Bounded MEM REQ channel queue (HN-F -> SN-F)

vars == <<
  rnfState, rnfData, rnfTxn, rniTxn, dir, poc, snfMem,
  archMem, lastReadOk, syscoReq, syscoAck, hnSyscoAck,
  reqQ, snpQ, rspQ, datQ, memReqQ
>>

-----------------------------------------------------------------------------
(* Helpers & Defaults *)

AnyRnfSyscoReq == \E r \in RNF : syscoReq[r]
DefaultAddr == CHOOSE a \in ADDR : TRUE
DefaultRnf  == CHOOSE r \in RNF  : TRUE

IdleRnfTxn == [
  op |-> "NONE", addr |-> DefaultAddr, stage |-> "IDLE",
  wbVal |-> 0, wbCancelled |-> FALSE, mkVal |-> 0, gotDbid |-> FALSE
]

IdleRniTxn == [
  op |-> "NONE", addr |-> DefaultAddr, stage |-> "IDLE", wrVal |-> 0
]

EmptyDir == [
  valid |-> FALSE, addr |-> DefaultAddr, sharers |-> {},
  hasOwner |-> FALSE, owner |-> DefaultRnf, dirty |-> FALSE
]

IdlePoc == [
  state |-> "IDLE", src |-> RNI, isRnf |-> FALSE, op |-> "NONE",
  addr |-> DefaultAddr, backInv |-> FALSE,
  snpWait |-> {}, snpTarget |-> DefaultRnf, snpAddr |-> DefaultAddr,
  dctHit |-> FALSE, fwdState |-> "CompI", snpRespState |-> "SnpI",
  snpGotData |-> FALSE, snpDataDirty |-> FALSE, snpData |-> 0,
  gotCompAck |-> FALSE
]

RemoveIdx(seq, i) ==
  [j \in 1..(Len(seq) - 1) |-> IF j < i THEN seq[j] ELSE seq[j + 1]]

IsDirtyState(s) == s \in {"UD", "SD"}

HasQueuedSnpFor(r) == \E i \in 1..Len(snpQ) : snpQ[i].tgt = r
HasQueuedRspFor(r) == \E i \in 1..Len(rspQ) : rspQ[i].tgt = r \/ rspQ[i].src = r
HasQueuedDatFor(r) == \E i \in 1..Len(datQ) : datQ[i].tgt = r \/ datQ[i].src = r

\* Non-snooping RN-I DMA targets lines not currently held by RN-Fs
LineUncachedByRnf(a) ==
  /\ \A r \in RNF : rnfState[r][a] = "I"
  /\ \A r \in RNF : rnfTxn[r].op = "NONE" \/ rnfTxn[r].addr # a
  /\ ~(poc.state # "IDLE" /\ poc.isRnf /\ poc.addr = a)
  /\ ~(dir.valid /\ dir.addr = a /\ dir.sharers # {})

NoRniOnLine(a) == rniTxn.op = "NONE" \/ rniTxn.addr # a

DirAfterDct(d, reqOp, reqSrc, reqAddr, snpTgt, snpResp, fwdSt) ==
  LET snpKeep == snpResp \in {"SnpSC", "SnpSD", "SnpSC_PD"}
      snpStillDirty == snpResp = "SnpSD"
      reqGotDirty == fwdSt \in {"CompUD_PD", "CompSD_PD"}
  IN IF reqOp = "ReadUnique" THEN
       [valid |-> TRUE, addr |-> reqAddr, sharers |-> {reqSrc},
        hasOwner |-> TRUE, owner |-> reqSrc, dirty |-> reqGotDirty]
     ELSE
       LET baseSh == IF d.valid /\ d.addr = reqAddr THEN d.sharers ELSE {}
           pruned == IF snpKeep THEN baseSh ELSE baseSh \ {snpTgt}
           nextSh == pruned \cup {reqSrc}
       IN IF nextSh = {reqSrc} THEN
            [valid |-> TRUE, addr |-> reqAddr, sharers |-> nextSh,
             hasOwner |-> TRUE, owner |-> reqSrc, dirty |-> reqGotDirty]
          ELSE IF reqGotDirty THEN
            [valid |-> TRUE, addr |-> reqAddr, sharers |-> nextSh,
             hasOwner |-> TRUE, owner |-> reqSrc, dirty |-> TRUE]
          ELSE IF snpKeep /\ snpStillDirty THEN
            [valid |-> TRUE, addr |-> reqAddr, sharers |-> nextSh,
             hasOwner |-> TRUE, owner |-> snpTgt, dirty |-> TRUE]
          ELSE
            [valid |-> TRUE, addr |-> reqAddr, sharers |-> nextSh,
             hasOwner |-> FALSE, owner |-> DefaultRnf, dirty |-> FALSE]

DirRemove(d, dropSet) ==
  LET rem == d.sharers \ dropSet
  IN IF rem = {} THEN EmptyDir
     ELSE IF d.hasOwner /\ d.owner \in dropSet THEN
       [d EXCEPT !.sharers = rem, !.hasOwner = FALSE, !.owner = DefaultRnf, !.dirty = FALSE]
     ELSE
       [d EXCEPT !.sharers = rem]

PickPrimary(d, others) ==
  IF d.hasOwner /\ d.owner \in others THEN d.owner
  ELSE CHOOSE r \in others : TRUE

\* Append all snoops for a set of RN-F targets (<= 2 targets)
EnqueueSnoops(q, targets, snpOp, sAddr, fwdNid) ==
  IF Cardinality(targets) = 1 THEN
    LET t1 == CHOOSE r \in targets : TRUE
    IN Append(q, [tgt |-> t1, op |-> snpOp, addr |-> sAddr, fwdNid |-> fwdNid])
  ELSE
    LET t1 == CHOOSE r \in targets : TRUE
        t2 == CHOOSE r \in (targets \ {t1}) : TRUE
    IN Append(Append(q, [tgt |-> t1, op |-> snpOp, addr |-> sAddr, fwdNid |-> fwdNid]),
                        [tgt |-> t2, op |-> snpOp, addr |-> sAddr, fwdNid |-> fwdNid])

-----------------------------------------------------------------------------
(* Initial State *)

Init ==
  /\ rnfState   = [r \in RNF |-> [a \in ADDR |-> "I"]]
  /\ rnfData    = [r \in RNF |-> [a \in ADDR |-> 0]]
  /\ rnfTxn     = [r \in RNF |-> IdleRnfTxn]
  /\ rniTxn     = IdleRniTxn
  /\ dir        = EmptyDir
  /\ poc        = IdlePoc
  /\ snfMem     = [a \in ADDR |-> 0]
  /\ archMem    = [a \in ADDR |-> 0]
  /\ lastReadOk = TRUE
  /\ syscoReq   = [r \in RNF |-> TRUE]
  /\ syscoAck   = [r \in RNF |-> TRUE]
  /\ hnSyscoAck = TRUE
  /\ reqQ       = <<>>
  /\ snpQ       = <<>>
  /\ rspQ       = <<>>
  /\ datQ       = <<>>
  /\ memReqQ    = <<>>

-----------------------------------------------------------------------------
(* 1. RN-F Local Store & Request Issuance *)

RnfLocalStore(r, a, v) ==
  /\ syscoReq[r] /\ syscoAck[r]
  /\ rnfTxn[r].op = "NONE"
  /\ ~HasQueuedSnpFor(r)
  /\ rnfState[r][a] \in {"UC", "UD"}
  /\ v = IF a = "a0" THEN (IF rnfData[r][a] = 1 THEN 2 ELSE 1) ELSE 1
  /\ rnfData[r][a] # v
  /\ rnfState' = [rnfState EXCEPT ![r][a] = "UD"]
  /\ rnfData'  = [rnfData  EXCEPT ![r][a] = v]
  /\ archMem'  = [archMem  EXCEPT ![a] = v]
  /\ UNCHANGED <<rnfTxn, rniTxn, dir, poc, snfMem, lastReadOk,
                 syscoReq, syscoAck, hnSyscoAck, reqQ, snpQ, rspQ, datQ, memReqQ>>

RnfIssueReadShared(r, a) ==
  /\ syscoReq[r] /\ syscoAck[r]
  /\ rnfTxn[r].op = "NONE"
  /\ rnfState[r][a] = "I"
  /\ NoRniOnLine(a)
  /\ ~HasQueuedSnpFor(r)
  /\ Len(reqQ) < MaxCredit
  /\ rnfTxn' = [rnfTxn EXCEPT ![r] = [IdleRnfTxn EXCEPT !.op = "ReadShared", !.addr = a, !.stage = "WAIT_DAT"]]
  /\ reqQ' = Append(reqQ, [src |-> r, op |-> "ReadShared", addr |-> a])
  /\ UNCHANGED <<rnfState, rnfData, rniTxn, dir, poc, snfMem, archMem, lastReadOk,
                 syscoReq, syscoAck, hnSyscoAck, snpQ, rspQ, datQ, memReqQ>>

RnfIssueReadUnique(r, a) ==
  /\ syscoReq[r] /\ syscoAck[r]
  /\ rnfTxn[r].op = "NONE"
  /\ rnfState[r][a] = "I"
  /\ NoRniOnLine(a)
  /\ ~HasQueuedSnpFor(r)
  /\ Len(reqQ) < MaxCredit
  /\ rnfTxn' = [rnfTxn EXCEPT ![r] = [IdleRnfTxn EXCEPT !.op = "ReadUnique", !.addr = a, !.stage = "WAIT_DAT"]]
  /\ reqQ' = Append(reqQ, [src |-> r, op |-> "ReadUnique", addr |-> a])
  /\ UNCHANGED <<rnfState, rnfData, rniTxn, dir, poc, snfMem, archMem, lastReadOk,
                 syscoReq, syscoAck, hnSyscoAck, snpQ, rspQ, datQ, memReqQ>>

RnfIssueMakeUnique(r, a, v) ==
  /\ syscoReq[r] /\ syscoAck[r]
  /\ rnfTxn[r].op = "NONE"
  /\ rnfState[r][a] \in {"SC", "SD"}
  /\ v = IF a = "a0" THEN (IF rnfData[r][a] = 1 THEN 2 ELSE 1) ELSE 1
  /\ rnfData[r][a] # v
  /\ NoRniOnLine(a)
  /\ ~HasQueuedSnpFor(r)
  /\ Len(reqQ) < MaxCredit
  /\ rnfTxn' = [rnfTxn EXCEPT ![r] = [IdleRnfTxn EXCEPT !.op = "MakeUnique", !.addr = a, !.stage = "WAIT_RSP", !.mkVal = v]]
  /\ reqQ' = Append(reqQ, [src |-> r, op |-> "MakeUnique", addr |-> a])
  /\ UNCHANGED <<rnfState, rnfData, rniTxn, dir, poc, snfMem, archMem, lastReadOk,
                 syscoReq, syscoAck, hnSyscoAck, snpQ, rspQ, datQ, memReqQ>>

RnfIssueWriteBackFull(r, a) ==
  /\ syscoReq[r] /\ syscoAck[r]
  /\ rnfTxn[r].op = "NONE"
  /\ IsDirtyState(rnfState[r][a])
  /\ ~HasQueuedSnpFor(r)
  /\ Len(reqQ) < MaxCredit
  /\ rnfState' = [rnfState EXCEPT ![r][a] = "I"]
  /\ rnfData'  = [rnfData  EXCEPT ![r][a] = 0]
  /\ rnfTxn'   = [rnfTxn EXCEPT ![r] = [IdleRnfTxn EXCEPT
       !.op = "WriteBackFull", !.addr = a, !.stage = "WAIT_RSP", !.wbVal = rnfData[r][a]]]
  /\ reqQ' = Append(reqQ, [src |-> r, op |-> "WriteBackFull", addr |-> a])
  /\ UNCHANGED <<rniTxn, dir, poc, snfMem, archMem, lastReadOk,
                 syscoReq, syscoAck, hnSyscoAck, snpQ, rspQ, datQ, memReqQ>>

RnfIssueEvict(r, a) ==
  /\ syscoReq[r] /\ syscoAck[r]
  /\ rnfTxn[r].op = "NONE"
  /\ rnfState[r][a] \in {"SC", "UC"}
  /\ ~HasQueuedSnpFor(r)
  /\ Len(reqQ) < MaxCredit
  /\ rnfState' = [rnfState EXCEPT ![r][a] = "I"]
  /\ rnfData'  = [rnfData  EXCEPT ![r][a] = 0]
  /\ rnfTxn'   = [rnfTxn EXCEPT ![r] = [IdleRnfTxn EXCEPT !.op = "Evict", !.addr = a, !.stage = "WAIT_RSP"]]
  /\ reqQ' = Append(reqQ, [src |-> r, op |-> "Evict", addr |-> a])
  /\ UNCHANGED <<rniTxn, dir, poc, snfMem, archMem, lastReadOk,
                 syscoReq, syscoAck, hnSyscoAck, snpQ, rspQ, datQ, memReqQ>>

-----------------------------------------------------------------------------
(* 2. RN-F Receiving RSP / DAT & Sending CopyBackWrData / CompAck *)

RnfRecvRsp ==
  /\ Len(rspQ) > 0
  /\ Head(rspQ).tgt \in RNF
  /\ LET m == Head(rspQ)
         r == m.tgt
         t == rnfTxn[r]
     IN /\ t.stage = "WAIT_RSP"
        /\ \/ /\ t.op = "Evict" /\ m.op = "Comp"
              /\ rnfTxn' = [rnfTxn EXCEPT ![r] = IdleRnfTxn]
              /\ rspQ'   = Tail(rspQ)
              /\ UNCHANGED <<rnfState, rnfData, archMem, datQ>>
           \/ /\ t.op = "MakeUnique" /\ m.op = "Comp"
              /\ rnfState' = [rnfState EXCEPT ![r][t.addr] = "UD"]
              /\ rnfData'  = [rnfData  EXCEPT ![r][t.addr] = t.mkVal]
              /\ archMem'  = [archMem  EXCEPT ![t.addr] = t.mkVal]
              /\ rnfTxn'   = [rnfTxn   EXCEPT ![r] = [IdleRnfTxn EXCEPT !.op = "MakeUnique", !.addr = t.addr, !.stage = "SEND_ACK"]]
              /\ rspQ'     = Tail(rspQ)
              /\ UNCHANGED datQ
           \/ /\ t.op = "WriteBackFull" /\ m.op = "CompDBIDResp"
              /\ Len(datQ) < MaxCredit
              /\ LET respCode == IF t.wbCancelled THEN "CompI" ELSE "CompUD_PD"
                     valSend  == IF t.wbCancelled THEN 0 ELSE t.wbVal
                 IN datQ' = Append(datQ, [src |-> r, tgt |-> HNF, op |-> "CopyBackWrData",
                                          resp |-> respCode, fwdState |-> "CompI", data |-> valSend])
              /\ rnfTxn' = [rnfTxn EXCEPT ![r] = IdleRnfTxn]
              /\ rspQ'   = Tail(rspQ)
              /\ UNCHANGED <<rnfState, rnfData, archMem>>
  /\ UNCHANGED <<rniTxn, dir, poc, snfMem, lastReadOk,
                 syscoReq, syscoAck, hnSyscoAck, reqQ, snpQ, memReqQ>>

RnfRecvCompData ==
  /\ Len(datQ) > 0
  /\ Head(datQ).tgt \in RNF
  /\ Head(datQ).op = "CompData"
  /\ LET m == Head(datQ)
         r == m.tgt
         t == rnfTxn[r]
         newSt == CASE m.resp = "CompSC"    -> "SC"
                    [] m.resp = "CompUC"    -> "UC"
                    [] m.resp = "CompUD_PD" -> "UD"
                    [] m.resp = "CompSD_PD" -> "SD"
                    [] OTHER -> "I"
     IN /\ t.stage = "WAIT_DAT"
        /\ t.op \in {"ReadShared", "ReadUnique"}
        /\ rnfState'   = [rnfState EXCEPT ![r][t.addr] = newSt]
        /\ rnfData'    = [rnfData  EXCEPT ![r][t.addr] = m.data]
        /\ lastReadOk' = (lastReadOk /\ (m.data = archMem[t.addr]))
        /\ rnfTxn'     = [rnfTxn   EXCEPT ![r] = [IdleRnfTxn EXCEPT !.op = t.op, !.addr = t.addr, !.stage = "SEND_ACK"]]
        /\ datQ'       = Tail(datQ)
  /\ UNCHANGED <<rniTxn, dir, poc, snfMem, archMem,
                 syscoReq, syscoAck, hnSyscoAck, reqQ, snpQ, rspQ, memReqQ>>

RnfSendCompAck(r) ==
  /\ rnfTxn[r].stage = "SEND_ACK"
  /\ Len(rspQ) < MaxCredit
  /\ rspQ'   = Append(rspQ, [src |-> r, tgt |-> HNF, op |-> "CompAck", resp |-> "CompI", fwdState |-> "CompI"])
  /\ rnfTxn' = [rnfTxn EXCEPT ![r] = IdleRnfTxn]
  /\ UNCHANGED <<rnfState, rnfData, rniTxn, dir, poc, snfMem, archMem, lastReadOk,
                 syscoReq, syscoAck, hnSyscoAck, reqQ, snpQ, datQ, memReqQ>>

-----------------------------------------------------------------------------
(* 3. RN-F Snoopee & DCT Peer-to-Peer Forwarding *)

RnfHandleSnoop ==
  /\ Len(snpQ) > 0
  /\ LET s == Head(snpQ)
         r == s.tgt
         a == s.addr
         t == rnfTxn[r]
         deferHazard ==
           /\ t.op # "NONE" /\ t.addr = a /\ t.stage = "SEND_ACK"
         hitPendingWb ==
           /\ t.op = "WriteBackFull" /\ t.addr = a /\ ~t.wbCancelled
         hasLine == hitPendingWb \/ (rnfState[r][a] # "I")
         wasDirty == hitPendingWb \/ IsDirtyState(rnfState[r][a])
         lineVal == IF hitPendingWb THEN t.wbVal ELSE rnfData[r][a]
         isFwd == s.op \in {"SnpSharedFwd", "SnpUniqueFwd"}
         isUniqFwd == s.op = "SnpUniqueFwd"
         isShFwd == s.op = "SnpSharedFwd"
         isInv == s.op \in {"SnpUniqueFwd", "SnpCleanInvalid", "SnpMakeInvalid"}
         isMakeInv == s.op = "SnpMakeInvalid"
         dctFwdSt ==
           IF isUniqFwd THEN (IF wasDirty THEN "CompUD_PD" ELSE "CompUC")
           ELSE (IF isShFwd /\ wasDirty THEN "CompSD_PD" ELSE "CompSC")
         newCacheSt == IF hitPendingWb \/ ~hasLine \/ isInv THEN "I" ELSE "SC"
     IN /\ ~deferHazard
        /\ \/ /\ (~hasLine \/ isMakeInv)
              /\ Len(rspQ) < MaxCredit
              /\ snpQ' = Tail(snpQ)
              /\ rspQ' = Append(rspQ, [src |-> r, tgt |-> HNF, op |-> "SnpResp", resp |-> "SnpI", fwdState |-> "CompI"])
              /\ rnfState' = IF isMakeInv THEN [rnfState EXCEPT ![r][a] = "I"] ELSE rnfState
              /\ rnfData'  = IF isMakeInv THEN [rnfData  EXCEPT ![r][a] = 0]   ELSE rnfData
              /\ rnfTxn'   = IF hitPendingWb /\ isMakeInv THEN [rnfTxn EXCEPT ![r].wbCancelled = TRUE, ![r].wbVal = 0] ELSE rnfTxn
              /\ UNCHANGED datQ
           \/ /\ hasLine /\ isFwd
              /\ Len(datQ) < MaxCredit /\ Len(rspQ) < MaxCredit
              /\ snpQ' = Tail(snpQ)
              /\ datQ' = Append(datQ, [src |-> r, tgt |-> s.fwdNid, op |-> "CompData",
                                       resp |-> dctFwdSt, fwdState |-> "CompI", data |-> lineVal])
              /\ rspQ' = Append(rspQ, [src |-> r, tgt |-> HNF, op |-> "SnpRespFwded",
                                       resp |-> IF newCacheSt = "I" THEN "SnpI" ELSE "SnpSC",
                                       fwdState |-> dctFwdSt])
              /\ rnfState' = [rnfState EXCEPT ![r][a] = newCacheSt]
              /\ rnfData'  = IF newCacheSt = "I" THEN [rnfData EXCEPT ![r][a] = 0] ELSE rnfData
              /\ rnfTxn'   = IF hitPendingWb THEN [rnfTxn EXCEPT ![r].wbCancelled = TRUE, ![r].wbVal = 0] ELSE rnfTxn
           \/ /\ hasLine /\ s.op = "SnpCleanInvalid"
              /\ snpQ' = Tail(snpQ)
              /\ rnfState' = [rnfState EXCEPT ![r][a] = "I"]
              /\ rnfData'  = [rnfData  EXCEPT ![r][a] = 0]
              /\ rnfTxn'   = IF hitPendingWb THEN [rnfTxn EXCEPT ![r].wbCancelled = TRUE, ![r].wbVal = 0] ELSE rnfTxn
              /\ IF wasDirty THEN
                   /\ Len(datQ) < MaxCredit
                   /\ datQ' = Append(datQ, [src |-> r, tgt |-> HNF, op |-> "SnpRespData",
                                            resp |-> "SnpI_PD", fwdState |-> "CompI", data |-> lineVal])
                   /\ UNCHANGED rspQ
                 ELSE
                   /\ Len(rspQ) < MaxCredit
                   /\ rspQ' = Append(rspQ, [src |-> r, tgt |-> HNF, op |-> "SnpResp", resp |-> "SnpI", fwdState |-> "CompI"])
                   /\ UNCHANGED datQ
  /\ UNCHANGED <<rniTxn, dir, poc, snfMem, archMem, lastReadOk,
                 syscoReq, syscoAck, hnSyscoAck, reqQ, memReqQ>>

-----------------------------------------------------------------------------
(* 4. RN-I (DMA) Non-Snooping ReadNoSnp & WriteNoSnpFull *)

RniIssueReadNoSnp(a) ==
  /\ rniTxn.op = "NONE"
  /\ (IF ~AnyRnfSyscoReq THEN a = "a0" ELSE a = "a1")
  /\ LineUncachedByRnf(a)
  /\ Len(reqQ) < MaxCredit
  /\ rniTxn' = [op |-> "ReadNoSnp", addr |-> a, stage |-> "WAIT_DAT", wrVal |-> 0]
  /\ reqQ'   = Append(reqQ, [src |-> RNI, op |-> "ReadNoSnp", addr |-> a])
  /\ UNCHANGED <<rnfState, rnfData, rnfTxn, dir, poc, snfMem, archMem, lastReadOk,
                 syscoReq, syscoAck, hnSyscoAck, snpQ, rspQ, datQ, memReqQ>>

RniIssueWriteNoSnpFull(a, v) ==
  /\ rniTxn.op = "NONE"
  /\ (IF ~AnyRnfSyscoReq THEN a = "a0" ELSE a = "a1")
  /\ LineUncachedByRnf(a)
  /\ v = IF a = "a0" THEN (IF snfMem[a] = 1 THEN 2 ELSE 1) ELSE 1
  /\ snfMem[a] # v
  /\ Len(reqQ) < MaxCredit
  /\ rniTxn' = [op |-> "WriteNoSnpFull", addr |-> a, stage |-> "WAIT_DBID", wrVal |-> v]
  /\ reqQ'   = Append(reqQ, [src |-> RNI, op |-> "WriteNoSnpFull", addr |-> a])
  /\ UNCHANGED <<rnfState, rnfData, rnfTxn, dir, poc, snfMem, archMem, lastReadOk,
                 syscoReq, syscoAck, hnSyscoAck, snpQ, rspQ, datQ, memReqQ>>

RniRecvReadData ==
  /\ Len(datQ) > 0
  /\ Head(datQ).tgt = RNI /\ Head(datQ).op = "CompData"
  /\ rniTxn.op = "ReadNoSnp" /\ rniTxn.stage = "WAIT_DAT"
  /\ lastReadOk' = (lastReadOk /\ (Head(datQ).data = archMem[rniTxn.addr]))
  /\ rniTxn' = IdleRniTxn
  /\ datQ'   = Tail(datQ)
  /\ UNCHANGED <<rnfState, rnfData, rnfTxn, dir, poc, snfMem, archMem,
                 syscoReq, syscoAck, hnSyscoAck, reqQ, snpQ, rspQ, memReqQ>>

RniRecvRsp ==
  /\ Len(rspQ) > 0
  /\ Head(rspQ).tgt = RNI
  /\ rniTxn.op = "WriteNoSnpFull"
  /\ \/ /\ rniTxn.stage = "WAIT_DBID" /\ Head(rspQ).op = "DBIDResp"
        /\ Len(datQ) < MaxCredit
        /\ datQ'   = Append(datQ, [src |-> RNI, tgt |-> HNF, op |-> "NonCopyBackWrData",
                                   resp |-> "CompI", fwdState |-> "CompI", data |-> rniTxn.wrVal])
        /\ rniTxn' = [rniTxn EXCEPT !.stage = "WAIT_COMP", !.wrVal = 0]
        /\ rspQ'   = Tail(rspQ)
     \/ /\ rniTxn.stage = "WAIT_COMP" /\ Head(rspQ).op = "Comp"
        /\ rniTxn' = IdleRniTxn
        /\ rspQ'   = Tail(rspQ)
        /\ UNCHANGED datQ
  /\ UNCHANGED <<rnfState, rnfData, rnfTxn, dir, poc, snfMem, archMem, lastReadOk,
                 syscoReq, syscoAck, hnSyscoAck, reqQ, snpQ, memReqQ>>

-----------------------------------------------------------------------------
(* 5. SYSCOREQ / SYSCOACK Disconnect & Reconnect *)

RnfSyscoDisconnectReq(r) ==
  /\ syscoReq[r] /\ syscoAck[r]
  /\ (r = "r0" \/ ~syscoAck["r0"])
  /\ poc.state = "IDLE" /\ reqQ = <<>>
  /\ rnfTxn[r].op = "NONE"
  /\ \A a \in ADDR : rnfState[r][a] = "I"
  /\ ~HasQueuedSnpFor(r)
  /\ syscoReq' = [syscoReq EXCEPT ![r] = FALSE]
  /\ UNCHANGED <<rnfState, rnfData, rnfTxn, rniTxn, dir, poc, snfMem, archMem, lastReadOk,
                 syscoAck, hnSyscoAck, reqQ, snpQ, rspQ, datQ, memReqQ>>

\* Intentionally does NOT wait on reqQ = <<>> so queued RN-I REQ never deadlocks disconnect!
HnSyscoAckDrop ==
  /\ hnSyscoAck
  /\ ~AnyRnfSyscoReq
  /\ poc.state = "IDLE"
  /\ snpQ = <<>> /\ rspQ = <<>> /\ datQ = <<>>
  /\ hnSyscoAck' = FALSE
  /\ UNCHANGED <<rnfState, rnfData, rnfTxn, rniTxn, dir, poc, snfMem, archMem, lastReadOk,
                 syscoReq, syscoAck, reqQ, snpQ, rspQ, datQ, memReqQ>>

RnfSyscoAckDrop(r) ==
  /\ ~syscoReq[r] /\ syscoAck[r]
  /\ ~HasQueuedSnpFor(r) /\ ~HasQueuedRspFor(r) /\ ~HasQueuedDatFor(r)
  /\ ~(dir.valid /\ r \in dir.sharers)
  /\ (AnyRnfSyscoReq \/ ~hnSyscoAck)
  /\ syscoAck' = [syscoAck EXCEPT ![r] = FALSE]
  /\ UNCHANGED <<rnfState, rnfData, rnfTxn, rniTxn, dir, poc, snfMem, archMem, lastReadOk,
                 syscoReq, hnSyscoAck, reqQ, snpQ, rspQ, datQ, memReqQ>>

RnfSyscoReconnectReq(r) ==
  /\ ~syscoReq[r] /\ ~syscoAck[r]
  /\ syscoReq' = [syscoReq EXCEPT ![r] = TRUE]
  /\ UNCHANGED <<rnfState, rnfData, rnfTxn, rniTxn, dir, poc, snfMem, archMem, lastReadOk,
                 syscoAck, hnSyscoAck, reqQ, snpQ, rspQ, datQ, memReqQ>>

HnSyscoAckRise ==
  /\ ~hnSyscoAck /\ AnyRnfSyscoReq
  /\ hnSyscoAck' = TRUE
  /\ UNCHANGED <<rnfState, rnfData, rnfTxn, rniTxn, dir, poc, snfMem, archMem, lastReadOk,
                 syscoReq, syscoAck, reqQ, snpQ, rspQ, datQ, memReqQ>>

RnfSyscoAckRise(r) ==
  /\ syscoReq[r] /\ ~syscoAck[r] /\ hnSyscoAck
  /\ syscoAck' = [syscoAck EXCEPT ![r] = TRUE]
  /\ UNCHANGED <<rnfState, rnfData, rnfTxn, rniTxn, dir, poc, snfMem, archMem, lastReadOk,
                 syscoReq, hnSyscoAck, reqQ, snpQ, rspQ, datQ, memReqQ>>

-----------------------------------------------------------------------------
(* 6. HN-F PoC State Machine (Combined Alloc+Lookup, DCT, DMT, Back-Invalidation) *)

\* Dispatch a request at HN-F (either fresh from reqQ or re-lookup after back-invalidation)
HnfDispatch(src, isRnf, op, addr, fromQueue) ==
  LET selfMask == IF isRnf THEN {src} ELSE {}
      tagMatch == dir.valid /\ (dir.addr = addr)
      tagConflict == dir.valid /\ (dir.addr # addr) /\ (dir.sharers # {})
      otherSharers == IF tagMatch THEN (dir.sharers \ selfMask) ELSE {}
      needDirAlloc == isRnf /\ op \in {"ReadShared", "ReadUnique", "MakeUnique"}
  IN \* Case 1: Directory tag conflict -> Back-Invalidation (SnpCleanInvalid to victim sharers)
     IF needDirAlloc /\ tagConflict THEN
       /\ Len(snpQ) + Cardinality(dir.sharers) <= MaxCredit
       /\ snpQ' = EnqueueSnoops(snpQ, dir.sharers, "SnpCleanInvalid", dir.addr, HNF)
       /\ poc' = [IdlePoc EXCEPT
            !.state = "SNP_WAIT", !.src = src, !.isRnf = isRnf, !.op = op, !.addr = addr,
            !.backInv = TRUE, !.snpWait = dir.sharers, !.snpAddr = dir.addr]
       /\ reqQ' = IF fromQueue THEN Tail(reqQ) ELSE reqQ
       /\ UNCHANGED <<dir, rspQ, memReqQ>>
     \* Case 2: Evict
     ELSE IF op = "Evict" THEN
       /\ Len(rspQ) < MaxCredit
       /\ dir'  = IF tagMatch /\ isRnf THEN DirRemove(dir, selfMask) ELSE dir
       /\ rspQ' = Append(rspQ, [src |-> HNF, tgt |-> src, op |-> "Comp", resp |-> "CompI", fwdState |-> "CompI"])
       /\ poc'  = IdlePoc
       /\ reqQ' = IF fromQueue THEN Tail(reqQ) ELSE reqQ
       /\ UNCHANGED <<snpQ, memReqQ>>
     \* Case 3: WriteBackFull
     ELSE IF op = "WriteBackFull" THEN
       /\ Len(rspQ) < MaxCredit
       /\ rspQ' = Append(rspQ, [src |-> HNF, tgt |-> src, op |-> "CompDBIDResp", resp |-> "CompI", fwdState |-> "CompI"])
       /\ poc'  = [IdlePoc EXCEPT !.state = "WAIT_RN_DAT", !.src = src, !.isRnf = TRUE, !.op = op, !.addr = addr]
       /\ reqQ' = IF fromQueue THEN Tail(reqQ) ELSE reqQ
       /\ UNCHANGED <<dir, snpQ, memReqQ>>
     \* Case 4: ReadNoSnp (RN-I non-DMT)
     ELSE IF op = "ReadNoSnp" THEN
       /\ Len(memReqQ) < MaxCredit
       /\ memReqQ' = Append(memReqQ, [op |-> "ReadNoSnp", addr |-> addr, retNid |-> HNF, dmt |-> FALSE, data |-> 0])
       /\ poc' = [IdlePoc EXCEPT !.state = "MEM_RD_WAIT", !.src = src, !.isRnf = FALSE, !.op = op, !.addr = addr]
       /\ reqQ' = IF fromQueue THEN Tail(reqQ) ELSE reqQ
       /\ UNCHANGED <<dir, snpQ, rspQ>>
     \* Case 5: WriteNoSnpFull (RN-I)
     ELSE IF op = "WriteNoSnpFull" THEN
       /\ Len(rspQ) < MaxCredit
       /\ rspQ' = Append(rspQ, [src |-> HNF, tgt |-> src, op |-> "DBIDResp", resp |-> "CompI", fwdState |-> "CompI"])
       /\ poc'  = [IdlePoc EXCEPT !.state = "WAIT_RN_DAT", !.src = src, !.isRnf = FALSE, !.op = op, !.addr = addr]
       /\ reqQ' = IF fromQueue THEN Tail(reqQ) ELSE reqQ
       /\ UNCHANGED <<dir, snpQ, memReqQ>>
     \* Case 6: ReadShared / ReadUnique -> DCT snoop if peer sharer, else True DMT ReadNoSnp
     ELSE IF op \in {"ReadShared", "ReadUnique"} THEN
       IF otherSharers # {} THEN
         LET primary == PickPrimary(dir, otherSharers)
             sOp == IF op = "ReadShared" THEN "SnpSharedFwd" ELSE "SnpUniqueFwd"
         IN /\ Len(snpQ) < MaxCredit
            /\ snpQ' = Append(snpQ, [tgt |-> primary, op |-> sOp, addr |-> addr, fwdNid |-> src])
            /\ poc'  = [IdlePoc EXCEPT
                 !.state = "SNP_WAIT", !.src = src, !.isRnf = TRUE, !.op = op, !.addr = addr,
                 !.snpWait = {primary}, !.snpTarget = primary, !.snpAddr = addr]
            /\ reqQ' = IF fromQueue THEN Tail(reqQ) ELSE reqQ
            /\ UNCHANGED <<dir, rspQ, memReqQ>>
       ELSE
         /\ Len(memReqQ) < MaxCredit
         /\ memReqQ' = Append(memReqQ, [op |-> "ReadNoSnp", addr |-> addr, retNid |-> src, dmt |-> TRUE, data |-> 0])
         /\ dir' = [valid |-> TRUE, addr |-> addr, sharers |-> {src}, hasOwner |-> TRUE, owner |-> src, dirty |-> FALSE]
         /\ poc' = [IdlePoc EXCEPT !.state = "WAIT_ACK", !.src = src, !.isRnf = TRUE, !.op = op, !.addr = addr]
         /\ reqQ' = IF fromQueue THEN Tail(reqQ) ELSE reqQ
         /\ UNCHANGED <<snpQ, rspQ>>
     \* Case 7: MakeUnique -> SnpMakeInvalid if peer sharers, else Comp(CompUC)
     ELSE
       IF otherSharers # {} THEN
         /\ Len(snpQ) + Cardinality(otherSharers) <= MaxCredit
         /\ snpQ' = EnqueueSnoops(snpQ, otherSharers, "SnpMakeInvalid", addr, HNF)
         /\ poc'  = [IdlePoc EXCEPT
              !.state = "SNP_WAIT", !.src = src, !.isRnf = TRUE, !.op = op, !.addr = addr,
              !.snpWait = otherSharers, !.snpAddr = addr]
         /\ reqQ' = IF fromQueue THEN Tail(reqQ) ELSE reqQ
         /\ UNCHANGED <<dir, rspQ, memReqQ>>
       ELSE
         /\ Len(rspQ) < MaxCredit
         /\ dir'  = [valid |-> TRUE, addr |-> addr, sharers |-> {src}, hasOwner |-> TRUE, owner |-> src, dirty |-> TRUE]
         /\ rspQ' = Append(rspQ, [src |-> HNF, tgt |-> src, op |-> "Comp", resp |-> "CompUC", fwdState |-> "CompI"])
         /\ poc'  = [IdlePoc EXCEPT !.state = "WAIT_ACK", !.src = src, !.isRnf = TRUE, !.op = op, !.addr = addr]
         /\ reqQ' = IF fromQueue THEN Tail(reqQ) ELSE reqQ
         /\ UNCHANGED <<snpQ, memReqQ>>

\* Allocate & dispatch from head of reqQ
\* RN-I allowed when AnyRnfSyscoReq \/ ~hnSyscoAck so RN-I never deadlocks when RN-Fs sleep!
HnfAllocReq ==
  /\ poc.state = "IDLE"
  /\ Len(reqQ) > 0
  /\ LET q == Head(reqQ)
         isRnf == q.src \in RNF
         allow == IF isRnf THEN AnyRnfSyscoReq ELSE (AnyRnfSyscoReq \/ ~hnSyscoAck)
     IN /\ allow
        /\ HnfDispatch(q.src, isRnf, q.op, q.addr, TRUE)
  /\ UNCHANGED <<rnfState, rnfData, rnfTxn, rniTxn, snfMem, archMem, lastReadOk,
                 syscoReq, syscoAck, hnSyscoAck, datQ>>

\* Re-lookup after directory back-invalidation finishes
HnfReLookup ==
  /\ poc.state = "LOOKUP"
  /\ HnfDispatch(poc.src, poc.isRnf, poc.op, poc.addr, FALSE)
  /\ UNCHANGED <<rnfState, rnfData, rnfTxn, rniTxn, snfMem, archMem, lastReadOk,
                 syscoReq, syscoAck, hnSyscoAck, datQ>>

\* HN-F receives RSP from RN-F (CompAck, SnpResp, SnpRespFwded)
HnfRecvRnRsp ==
  /\ Len(rspQ) > 0
  /\ Head(rspQ).tgt = HNF
  /\ poc.state # "IDLE"
  /\ LET m == Head(rspQ)
     IN /\ rspQ' = Tail(rspQ)
        /\ IF m.op = "CompAck" THEN
             poc' = IF poc.state = "WAIT_ACK" THEN IdlePoc
                    ELSE [poc EXCEPT !.gotCompAck = TRUE]
           ELSE
             poc' = [poc EXCEPT
               !.snpWait = poc.snpWait \ {m.src},
               !.snpRespState = m.resp,
               !.dctHit = IF m.op = "SnpRespFwded" THEN TRUE ELSE poc.dctHit,
               !.fwdState = IF m.op = "SnpRespFwded" THEN m.fwdState ELSE poc.fwdState]
  /\ UNCHANGED <<rnfState, rnfData, rnfTxn, rniTxn, dir, snfMem, archMem, lastReadOk,
                 syscoReq, syscoAck, hnSyscoAck, reqQ, snpQ, datQ, memReqQ>>

\* HN-F receives DAT from RN-F/RN-I (SnpRespData, CopyBackWrData, NonCopyBackWrData)
HnfRecvRnDat ==
  /\ Len(datQ) > 0
  /\ Head(datQ).tgt = HNF
  /\ Head(datQ).op \in {"SnpRespData", "CopyBackWrData", "NonCopyBackWrData"}
  /\ poc.state # "IDLE"
  /\ LET m == Head(datQ)
     IN IF m.op = "SnpRespData" THEN
          /\ datQ' = Tail(datQ)
          /\ poc' = [poc EXCEPT
               !.snpWait = poc.snpWait \ {m.src},
               !.snpGotData = TRUE,
               !.snpRespState = m.resp,
               !.snpDataDirty = (m.resp = "SnpI_PD"),
               !.snpData = m.data]
          /\ UNCHANGED <<dir, memReqQ>>
        ELSE IF m.op = "CopyBackWrData" /\ m.resp = "CompI" THEN
          \* Cancelled WB: drop writeback cleanly and remove requester from directory
          /\ datQ' = Tail(datQ)
          /\ dir'  = IF dir.valid /\ dir.addr = poc.addr THEN DirRemove(dir, {poc.src}) ELSE dir
          /\ poc'  = IdlePoc
          /\ UNCHANGED memReqQ
        ELSE
          \* Active CopyBackWrData or RN-I NonCopyBackWrData -> issue WriteNoSnpFull to SN-F
          /\ poc.state = "WAIT_RN_DAT"
          /\ Len(memReqQ) < MaxCredit
          /\ datQ' = Tail(datQ)
          /\ memReqQ' = Append(memReqQ, [op |-> "WriteNoSnpFull", addr |-> poc.addr,
                                         retNid |-> HNF, dmt |-> FALSE, data |-> m.data])
          /\ poc' = [poc EXCEPT !.state = "MEM_WR_WAIT"]
          /\ UNCHANGED dir
  /\ UNCHANGED <<rnfState, rnfData, rnfTxn, rniTxn, snfMem, archMem, lastReadOk,
                 syscoReq, syscoAck, hnSyscoAck, reqQ, snpQ, rspQ>>

\* P_SNP_WAIT completion
HnfSnpDone ==
  /\ poc.state = "SNP_WAIT"
  /\ poc.snpWait = {}
  /\ IF poc.backInv THEN
       /\ dir' = EmptyDir
       /\ IF poc.snpGotData /\ poc.snpDataDirty THEN
            /\ Len(memReqQ) < MaxCredit
            /\ memReqQ' = Append(memReqQ, [op |-> "WriteNoSnpFull", addr |-> poc.snpAddr,
                                           retNid |-> HNF, dmt |-> FALSE, data |-> poc.snpData])
            /\ poc' = [IdlePoc EXCEPT !.state = "MEM_WR_WAIT", !.src = poc.src, !.isRnf = poc.isRnf,
                                      !.op = poc.op, !.addr = poc.addr, !.backInv = TRUE]
            /\ UNCHANGED rspQ
          ELSE
            /\ poc' = [IdlePoc EXCEPT !.state = "LOOKUP", !.src = poc.src, !.isRnf = poc.isRnf,
                                      !.op = poc.op, !.addr = poc.addr]
            /\ UNCHANGED <<memReqQ, rspQ>>
     ELSE IF poc.op \in {"ReadShared", "ReadUnique"} THEN
       IF poc.dctHit THEN
         /\ dir' = DirAfterDct(dir, poc.op, poc.src, poc.addr, poc.snpTarget, poc.snpRespState, poc.fwdState)
         /\ poc' = IF poc.gotCompAck THEN IdlePoc
                   ELSE [IdlePoc EXCEPT !.state = "WAIT_ACK", !.src = poc.src, !.isRnf = TRUE,
                                        !.op = poc.op, !.addr = poc.addr]
         /\ UNCHANGED <<memReqQ, rspQ>>
       ELSE
         \* Snoop miss (cancelled WB / silent evict) -> fallback to DMT SN-F ReadNoSnp
         /\ Len(memReqQ) < MaxCredit
         /\ dir' = [valid |-> TRUE, addr |-> poc.addr, sharers |-> {poc.src},
                    hasOwner |-> TRUE, owner |-> poc.src, dirty |-> FALSE]
         /\ memReqQ' = Append(memReqQ, [op |-> "ReadNoSnp", addr |-> poc.addr,
                                        retNid |-> poc.src, dmt |-> TRUE, data |-> 0])
         /\ poc' = [IdlePoc EXCEPT !.state = "WAIT_ACK", !.src = poc.src, !.isRnf = TRUE,
                                   !.op = poc.op, !.addr = poc.addr]
         /\ UNCHANGED rspQ
     ELSE \* MakeUnique
       /\ Len(rspQ) < MaxCredit
       /\ dir'  = [valid |-> TRUE, addr |-> poc.addr, sharers |-> {poc.src},
                   hasOwner |-> TRUE, owner |-> poc.src, dirty |-> TRUE]
       /\ rspQ' = Append(rspQ, [src |-> HNF, tgt |-> poc.src, op |-> "Comp", resp |-> "CompUC", fwdState |-> "CompI"])
       /\ poc'  = [IdlePoc EXCEPT !.state = "WAIT_ACK", !.src = poc.src, !.isRnf = TRUE,
                                  !.op = poc.op, !.addr = poc.addr]
       /\ UNCHANGED memReqQ
  /\ UNCHANGED <<rnfState, rnfData, rnfTxn, rniTxn, snfMem, archMem, lastReadOk,
                 syscoReq, syscoAck, hnSyscoAck, reqQ, snpQ, datQ>>

-----------------------------------------------------------------------------
(* 7. SN-F Backing Memory Endpoint (True DMT ReadNoSnp + WriteNoSnpFull) *)

SnfHandleReq ==
  /\ Len(memReqQ) > 0
  /\ LET m == Head(memReqQ)
     IN \/ \* DMT ReadNoSnp (SN-F -> RN-F direct CompData) OR Non-DMT ReadNoSnp (SN-F -> RN-I relay)
           /\ m.op = "ReadNoSnp"
           /\ Len(datQ) < MaxCredit
           /\ memReqQ' = Tail(memReqQ)
           /\ IF m.dmt THEN
                /\ datQ' = Append(datQ, [src |-> SNF, tgt |-> m.retNid, op |-> "CompData",
                                         resp |-> "CompUC", fwdState |-> "CompI", data |-> snfMem[m.addr]])
                /\ UNCHANGED <<poc, dir, rspQ, snfMem, archMem>>
              ELSE
                /\ poc.state = "MEM_RD_WAIT"
                /\ datQ' = Append(datQ, [src |-> HNF, tgt |-> poc.src, op |-> "CompData",
                                         resp |-> "CompI", fwdState |-> "CompI", data |-> snfMem[m.addr]])
                /\ poc' = IdlePoc
                /\ UNCHANGED <<dir, rspQ, snfMem, archMem>>
        \/ \* WriteNoSnpFull: commit to snfMem and complete HN-F MEM_WR_WAIT
           /\ m.op = "WriteNoSnpFull"
           /\ poc.state = "MEM_WR_WAIT"
           /\ memReqQ' = Tail(memReqQ)
           /\ snfMem'  = [snfMem EXCEPT ![m.addr] = m.data]
           /\ archMem' = IF (~poc.backInv /\ poc.op = "WriteNoSnpFull")
                         THEN [archMem EXCEPT ![m.addr] = m.data]
                         ELSE archMem
           /\ IF poc.backInv THEN
                /\ poc' = [IdlePoc EXCEPT !.state = "LOOKUP", !.src = poc.src, !.isRnf = poc.isRnf,
                                          !.op = poc.op, !.addr = poc.addr]
                /\ UNCHANGED <<dir, rspQ, datQ>>
              ELSE IF poc.op = "WriteBackFull" THEN
                /\ dir' = IF dir.valid /\ dir.addr = poc.addr THEN DirRemove(dir, {poc.src}) ELSE dir
                /\ poc' = IdlePoc
                /\ UNCHANGED <<rspQ, datQ>>
              ELSE \* RN-I WriteNoSnpFull -> Comp(CompI) to RN-I
                /\ Len(rspQ) < MaxCredit
                /\ rspQ' = Append(rspQ, [src |-> HNF, tgt |-> poc.src, op |-> "Comp", resp |-> "CompI", fwdState |-> "CompI"])
                /\ poc'  = IdlePoc
                /\ UNCHANGED <<dir, datQ>>
  /\ UNCHANGED <<rnfState, rnfData, rnfTxn, rniTxn, lastReadOk,
                 syscoReq, syscoAck, hnSyscoAck, reqQ, snpQ>>

-----------------------------------------------------------------------------
(* Next-State Relation & Fairness *)

Next ==
  \/ \E r \in RNF, a \in ADDR, v \in WRITE_VAL : RnfLocalStore(r, a, v)
  \/ \E r \in RNF, a \in ADDR : RnfIssueReadShared(r, a)
  \/ \E r \in RNF, a \in ADDR : RnfIssueReadUnique(r, a)
  \/ \E r \in RNF, a \in ADDR, v \in WRITE_VAL : RnfIssueMakeUnique(r, a, v)
  \/ \E r \in RNF, a \in ADDR : RnfIssueWriteBackFull(r, a)
  \/ \E r \in RNF, a \in ADDR : RnfIssueEvict(r, a)
  \/ RnfRecvRsp
  \/ RnfRecvCompData
  \/ \E r \in RNF : RnfSendCompAck(r)
  \/ RnfHandleSnoop
  \/ \E a \in ADDR : RniIssueReadNoSnp(a)
  \/ \E a \in ADDR, v \in WRITE_VAL : RniIssueWriteNoSnpFull(a, v)
  \/ RniRecvReadData
  \/ RniRecvRsp
  \/ \E r \in RNF : RnfSyscoDisconnectReq(r)
  \/ HnSyscoAckDrop
  \/ \E r \in RNF : RnfSyscoAckDrop(r)
  \/ \E r \in RNF : RnfSyscoReconnectReq(r)
  \/ HnSyscoAckRise
  \/ \E r \in RNF : RnfSyscoAckRise(r)
  \/ HnfAllocReq
  \/ HnfReLookup
  \/ HnfRecvRnRsp
  \/ HnfRecvRnDat
  \/ HnfSnpDone
  \/ SnfHandleReq

RnfProgress ==
  \/ RnfRecvRsp
  \/ RnfRecvCompData
  \/ RnfHandleSnoop
  \/ (\E r \in RNF : RnfSendCompAck(r))

RniProgress ==
  \/ RniRecvReadData
  \/ RniRecvRsp

HnfSnfProgress ==
  \/ HnfReLookup
  \/ HnfRecvRnRsp
  \/ HnfRecvRnDat
  \/ HnfSnpDone
  \/ SnfHandleReq

SyscoRiseProgress ==
  \/ HnSyscoAckRise
  \/ (\E r \in RNF : RnfSyscoAckRise(r))

Fairness ==
  /\ SF_vars(HnfAllocReq)
  /\ SF_vars(HnSyscoAckDrop)
  /\ \A r \in RNF : SF_vars(RnfSyscoAckDrop(r))
  /\ WF_vars(RnfProgress)
  /\ WF_vars(RniProgress)
  /\ WF_vars(HnfSnfProgress)
  /\ WF_vars(SyscoRiseProgress)

Spec == Init /\ [][Next]_vars /\ Fairness

-----------------------------------------------------------------------------
(* Safety & Liveness Properties *)

TypeOK ==
  /\ rnfState \in [RNF -> [ADDR -> CacheStates]]
  /\ rnfData  \in [RNF -> [ADDR -> VAL]]
  /\ snfMem   \in [ADDR -> VAL]
  /\ archMem  \in [ADDR -> VAL]
  /\ lastReadOk \in BOOLEAN
  /\ syscoReq \in [RNF -> BOOLEAN]
  /\ syscoAck \in [RNF -> BOOLEAN]
  /\ hnSyscoAck \in BOOLEAN
  /\ poc.state \in PocStates
  /\ dir.valid \in BOOLEAN
  /\ dir.sharers \subseteq RNF
  /\ Len(reqQ) <= MaxCredit
  /\ Len(snpQ) <= MaxCredit
  /\ Len(rspQ) <= MaxCredit
  /\ Len(datQ) <= MaxCredit
  /\ Len(memReqQ) <= MaxCredit

SWMR ==
  \A a \in ADDR :
    /\ \A r1, r2 \in RNF :
         (r1 # r2 /\ rnfState[r1][a] \in {"UC", "UD"}) => rnfState[r2][a] = "I"
    /\ \A r1, r2 \in RNF :
         (r1 # r2 /\ IsDirtyState(rnfState[r1][a])) => ~IsDirtyState(rnfState[r2][a])

DataConsistency ==
  /\ lastReadOk
  /\ \A r \in RNF, a \in ADDR :
       rnfState[r][a] # "I" => rnfData[r][a] = archMem[a]

DirConsistency ==
  /\ (~dir.valid) => (dir.sharers = {} /\ ~dir.hasOwner /\ ~dir.dirty)
  /\ dir.dirty => dir.hasOwner
  /\ dir.hasOwner => (dir.valid /\ dir.owner \in dir.sharers)
  /\ \A r \in RNF, a \in ADDR :
       rnfState[r][a] # "I" =>
         \/ (dir.valid /\ dir.addr = a /\ r \in dir.sharers)
         \/ (poc.state # "IDLE" /\ (poc.addr = a \/ (poc.backInv /\ poc.snpAddr = a)))
  /\ \A i \in 1..Len(snpQ) :
       LET r == snpQ[i].tgt IN (syscoReq[r] \/ syscoAck[r])

NoCreditDeadlock ==
  /\ Len(reqQ) <= MaxCredit
  /\ Len(snpQ) <= MaxCredit
  /\ Len(rspQ) <= MaxCredit
  /\ Len(datQ) <= MaxCredit
  /\ Len(memReqQ) <= MaxCredit

NoStuckTxn ==
  /\ \A r \in RNF : [](rnfTxn[r].op # "NONE" => <>(rnfTxn[r].op = "NONE"))
  /\ [](rniTxn.op # "NONE" => <>(rniTxn.op = "NONE"))
  /\ \A r \in RNF : [](~syscoReq[r] => <>(~syscoAck[r]))

=============================================================================
