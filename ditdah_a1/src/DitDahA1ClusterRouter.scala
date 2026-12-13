// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import java.lang.foreign.Arena
import org.llvm.mlir.scalalib.capi.ir.{Block, Context}

/** One direction of an inter-station 4-channel CoherentLink ring hop. */
class RingHopBundle(parameter: CoherentLinkParameter) extends Bundle:
  val req = Aligned(new Decoupled(new CoherentReq(parameter)))
  val snp = Aligned(new Decoupled(new CoherentSnp(parameter)))
  val rsp = Aligned(new Decoupled(new CoherentRsp(parameter)))
  val dat = Aligned(new Decoupled(new CoherentDat(parameter)))

class DitDahA1ClusterRouterIO(parameter: DitDahA1Parameter) extends HWBundle(parameter):
  private val lp = parameter.coherentLinkParameter
  val clock = Flipped(Clock())
  val reset = Flipped(Reset())
  val nodeId = Flipped(UInt(2))
  // Local Request Node (Cluster tile, nodeId 0..3)
  val rn = Flipped(new CoherentLinkPort(lp))
  // Local Home Node (Snoop Filter / optional L3 slice, nodeId 4..7)
  val hn = Aligned(new CoherentLinkPort(lp))
  // Planar 2x2 C4 ring neighbors: X flips horizontal neighbor (0<->1, 3<->2), Y flips vertical (0<->3, 1<->2)
  val xOut = Aligned(new RingHopBundle(lp))
  val xIn = Flipped(new RingHopBundle(lp))
  val yOut = Aligned(new RingHopBundle(lp))
  val yIn = Flipped(new RingHopBundle(lp))

/** Dimension-ordered XY router for the 4-station 2x2 planar C4 ring (0-1-2-3-0).
  * Gray-coded coordinates x(n)=n[0]^n[1], y(n)=n[1] map X/Y hops onto the exact 4 C4 links
  * while eliminating all cyclic channel dependencies (X -> Y -> Local, max 2 hops, zero VCs).
  */
@generator
object DitDahA1ClusterRouter extends Generator[DitDahA1Parameter, DitDahA1UnitLayers, DitDahA1ClusterRouterIO, DitDahA1UnitProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1ClusterRouter"

  private def mux2[T <: Bundle](
    in0: Referable[Decoupled[T]],
    in1: Referable[Decoupled[T]],
    out: Referable[Decoupled[T]],
    isLast: Option[Referable[T] => Referable[Bool]]
  )(using Arena, Context, Block, InstanceContext, ClockScope, ResetScope): Unit =
    val rr = RegInit(false.B)
    val locked = RegInit(false.B)
    val lockSel = RegInit(false.B)
    val sel = locked.?(lockSel, (in0.valid & in1.valid).?(rr, in1.valid))
    val anyV = locked.?(lockSel.?(in1.valid, in0.valid), in0.valid | in1.valid)
    out.valid := anyV
    out.bits :<= in0.bits
    when(sel) { out.bits :<= in1.bits }
    in0.ready := anyV & !sel & out.ready
    in1.ready := anyV & sel & out.ready
    val outLast = isLast.map(fn => sel.?(fn(in1.bits), fn(in0.bits)))
    when(anyV) {
      outLast match
        case Some(last) =>
          when(out.ready & last) { locked := false.B; rr := !sel }
            .otherwise { locked := true.B; lockSel := sel }
        case None =>
          when(out.ready) { locked := false.B; rr := !sel }
            .otherwise { locked := true.B; lockSel := sel }
    }

  private def routeChannel[T <: Bundle](
    twoStations: Boolean,
    gen: => T,
    selfId: Referable[UInt],
    localIn: Referable[Decoupled[T]],
    localOut: Referable[Decoupled[T]],
    xIn: Referable[Decoupled[T]],
    xOut: Referable[Decoupled[T]],
    yIn: Referable[Decoupled[T]],
    yOut: Referable[Decoupled[T]],
    dstOf: Referable[T] => Referable[UInt],
    isLast: Option[Referable[T] => Referable[Bool]]
  )(using Arena, Context, Block, InstanceContext, ClockScope, ResetScope): Unit =
    def coordX(n: Referable[UInt]): Referable[Bool] = n.asBits.bit(0) ^ n.asBits.bit(1)
    def coordY(n: Referable[UInt]): Referable[Bool] = n.asBits.bit(1)

    val selfX = coordX(selfId)
    val selfY = coordY(selfId)

    val locDst = dstOf(localIn.bits).asBits.bits(1, 0).asUInt
    val locGoX = coordX(locDst) ^ selfX
    val locGoY = !locGoX & (coordY(locDst) ^ selfY)
    val locGoL = !locGoX & !locGoY

    val xDst = dstOf(xIn.bits).asBits.bits(1, 0).asUInt
    val xGoY = coordY(xDst) ^ selfY
    val xGoL = !xGoY

    // xOut: ONLY localIn can enter X (dimension-ordered XY -> zero X-to-X turns!)
    val xOutPre = Wire(new Decoupled(gen))
    xOutPre.valid := localIn.valid & locGoX
    xOutPre.bits :<= localIn.bits
    DitDahA1CoherentLinkSlice.skid(gen, xOutPre, xOut)

    if twoStations then
      yOut.valid := false.B
      yOut.bits :<= yIn.bits
      yIn.ready := false.B
      val fromX = Wire(new Decoupled(gen))
      val fromLocal = Wire(new Decoupled(gen))
      fromX.valid := xIn.valid & xGoL
      fromX.bits :<= xIn.bits
      fromLocal.valid := localIn.valid & locGoL
      fromLocal.bits :<= localIn.bits
      mux2(fromX, fromLocal, localOut, isLast)
      xIn.ready := xGoL & fromX.ready
      localIn.ready := locGoX.?(xOutPre.ready, locGoL & fromLocal.ready)
      return

    // yOut: 2-to-1 frame-locked mux (xIn turning X->Y, or localIn going Y directly)
    val yFromX = Wire(new Decoupled(gen))
    yFromX.valid := xIn.valid & xGoY
    yFromX.bits :<= xIn.bits
    val yFromLoc = Wire(new Decoupled(gen))
    yFromLoc.valid := localIn.valid & locGoY
    yFromLoc.bits :<= localIn.bits
    val yOutPre = Wire(new Decoupled(gen))
    mux2(yFromX, yFromLoc, yOutPre, isLast)
    DitDahA1CoherentLinkSlice.skid(gen, yOutPre, yOut)

    // localOut: 3-to-1 frame-locked RR mux (yIn ALWAYS ejects, xIn when xGoL, localIn when locGoL)
    val ejCands = Seq(yIn.valid, xIn.valid & xGoL, localIn.valid & locGoL)
    val ejRr = RegInit(0.U(2))
    val ejLock = RegInit(false.B)
    val ejLockSrc = RegInit(0.U(2))
    val ejSel = ejLock.?(ejLockSrc, DitDahA1MemoryArbiter.select(ejCands, ejRr))
    val ejAny = ejLock.?(
      (ejLockSrc === 0.U(2)).?(ejCands(0), (ejLockSrc === 1.U(2)).?(ejCands(1), ejCands(2))),
      ejCands.reduce(_ | _))

    localOut.valid := ejAny
    localOut.bits :<= yIn.bits
    when(ejSel === 1.U(2)) { localOut.bits :<= xIn.bits }
    when(ejSel === 2.U(2)) { localOut.bits :<= localIn.bits }

    yIn.ready := ejAny & (ejSel === 0.U(2)) & localOut.ready
    xIn.ready := xGoY.?(yFromX.ready, ejAny & (ejSel === 1.U(2)) & localOut.ready)
    localIn.ready := locGoX.?(xOutPre.ready, locGoY.?(yFromLoc.ready, ejAny & (ejSel === 2.U(2)) & localOut.ready))

    val ejLast = isLast.map(fn => (ejSel === 0.U(2)).?(fn(yIn.bits), (ejSel === 1.U(2)).?(fn(xIn.bits), fn(localIn.bits))))
    when(ejAny) {
      ejLast match
        case Some(last) =>
          when(localOut.ready & last) {
            ejLock := false.B
            ejRr := (ejSel === 2.U(2)).?(0.U(2), (ejSel + 1.U(2)).asBits.bits(1, 0).asUInt)
          }.otherwise {
            ejLock := true.B
            ejLockSrc := ejSel
          }
        case None =>
          when(localOut.ready) {
            ejLock := false.B
            ejRr := (ejSel === 2.U(2)).?(0.U(2), (ejSel + 1.U(2)).asBits.bits(1, 0).asUInt)
          }.otherwise {
            ejLock := true.B
            ejLockSrc := ejSel
          }
    }

  def architecture(parameter: DitDahA1Parameter) =
    require(parameter.clusterInterconnect, "DitDahA1ClusterRouter requires clusterInterconnect")
    val io = summon[Interface[DitDahA1ClusterRouterIO]]
    given ClockScope = ClockScope.posedge(io.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset)

    val lp = parameter.coherentLinkParameter
    val twoStations = parameter.clusterCount == 2

    // 1. REQ channel: RN -> HN[PA[9:8]] (strict class 0)
    routeChannel(
      twoStations, new CoherentReq(lp),
      io.nodeId, io.rn.req, io.hn.req,
      io.xIn.req, io.xOut.req, io.yIn.req, io.yOut.req,
      _.dstId, None)

    // 2. SNP channel: HN -> RN[peer] (strict class 1, never blocked by REQ!)
    routeChannel(
      twoStations, new CoherentSnp(lp),
      io.nodeId, io.hn.snp, io.rn.snp,
      io.xIn.snp, io.xOut.snp, io.yIn.snp, io.yOut.snp,
      _.dstId, None)

    // 3. RSP channel: RN <-> HN (strict class 2, dstId[2]=1 -> HN, dstId[2]=0 -> RN)
    val rspLocIn = Wire(new Decoupled(new CoherentRsp(lp)))
    val rspLocOut = Wire(new Decoupled(new CoherentRsp(lp)))
    mux2(io.rn.rspOut, io.hn.rspIn, rspLocIn, None)
    routeChannel(
      twoStations, new CoherentRsp(lp),
      io.nodeId, rspLocIn, rspLocOut,
      io.xIn.rsp, io.xOut.rsp, io.yIn.rsp, io.yOut.rsp,
      _.dstId, None)
    val rspToHn = rspLocOut.bits.dstId.asBits.bit(2)
    io.hn.rspOut.valid := rspLocOut.valid & rspToHn
    io.hn.rspOut.bits :<= rspLocOut.bits
    io.rn.rspIn.valid := rspLocOut.valid & !rspToHn
    io.rn.rspIn.bits :<= rspLocOut.bits
    rspLocOut.ready := rspToHn.?(io.hn.rspOut.ready, io.rn.rspIn.ready)

    // 4. DAT channel: RN <-> HN & direct RN -> RN C2C (strict class 2, frame-locked multi-beat!)
    val datLocIn = Wire(new Decoupled(new CoherentDat(lp)))
    val datLocOut = Wire(new Decoupled(new CoherentDat(lp)))
    mux2(io.rn.datOut, io.hn.datIn, datLocIn, Some(_.last))
    routeChannel(
      twoStations, new CoherentDat(lp),
      io.nodeId, datLocIn, datLocOut,
      io.xIn.dat, io.xOut.dat, io.yIn.dat, io.yOut.dat,
      _.dstId, Some(_.last))
    val datToHn = datLocOut.bits.dstId.asBits.bit(2)
    io.hn.datOut.valid := datLocOut.valid & datToHn
    io.hn.datOut.bits :<= datLocOut.bits
    io.rn.datIn.valid := datLocOut.valid & !datToHn
    io.rn.datIn.bits :<= datLocOut.bits
    datLocOut.ready := datToHn.?(io.hn.datOut.ready, io.rn.datIn.ready)

    DitDahA1InterconnectFormal.clusterRouter(parameter, io)
