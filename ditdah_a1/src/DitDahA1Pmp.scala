// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import java.lang.foreign.Arena
import org.llvm.mlir.scalalib.capi.ir.{Block, Context}

class DitDahA1PmpIO(parameter: DitDahA1Parameter) extends HWBundle(parameter):
  val state = Flipped(new PmpState(parameter))
  val address = Flipped(UInt(64))
  val size = Flipped(UInt(3))
  val pageSize = Option.when(parameter.enableTranslation && (parameter.iCacheBytes != 0 || parameter.enableViptFast))(Flipped(UInt(3)))
  val write = Flipped(Bool())
  val fetch = Flipped(Bool())
  val atomic = Flipped(Bool())
  val executeRead = Option.when(parameter.enableHypervisorMode)(Flipped(Bool()))
  val management = Option.when(parameter.enableZicbom)(Flipped(Bool()))
  val privilege = Flipped(UInt(2))
  val alignedAccess = Option.when(parameter.hasNativeVectorMemory)(Flipped(Bool()))
  val vectorEntries = Option.when(parameter.enableVector && parameter.pmpEntries > 0)(
    Aligned(Bits(3 + 2 * parameter.pmpEntries)))
  val allowed = Aligned(Bool())
  val pageRwAllowed = Option.when(parameter.enableTranslation && parameter.enableViptFast)(Aligned(UInt(2)))
  val permissions = Option.when(parameter.enableZicboz || parameter.enableZicbom)(Aligned(UInt(3)))

@generator
object DitDahA1Pmp extends Generator[DitDahA1Parameter, DitDahA1UnitLayers, DitDahA1PmpIO, DitDahA1UnitProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1Pmp"

  // On a NAPOT match, bit j is masked iff napot and all lower bits of point are ones.
  // 4-bit-grouped parallel prefix-AND tree used once on CSR write (never replicated across PMP checkers).
  def napotCmpMask(point: Referable[Bits], napot: Referable[Bool])(using Arena, Context, Block, InstanceContext): Referable[Bits] =
    val w = point.width
    val groups = (w + 3) / 4
    val groupAll: Seq[Referable[Bool]] = (0 until groups).map { g =>
      val lo = g * 4
      val hi = math.min(lo + 3, w - 1)
      val gw = hi - lo + 1
      point.bits(hi, lo) === ((1 << gw) - 1).B(gw)
    }
    val prefixAll = groupAll.toArray
    var stride = 1
    while stride < groups do
      for g <- (groups - 1).to(stride).by(-1) do
        if ((g / stride) & 1) == 1 then
          val anchor = (g / stride) * stride - 1
          prefixAll(g) = prefixAll(g) & prefixAll(anchor)
      stride <<= 1
    val groupPrefix = Array.ofDim[Referable[Bool]](groups)
    groupPrefix(0) = napot
    for g <- 1 until groups do
      groupPrefix(g) = napot & prefixAll(g - 1)
    val maskBits = (0 until w).map { j =>
      val g = j / 4
      val k = j % 4
      val carry = k match
        case 0 => groupPrefix(g)
        case 1 => groupPrefix(g) & point.bit(g * 4)
        case 2 => groupPrefix(g) & point.bit(g * 4) & point.bit(g * 4 + 1)
        case _ => groupPrefix(g) & (point.bits(g * 4 + 2, g * 4) === 7.B(3))
      (!carry).asBits
    }
    maskBits.reverse.reduce(_ ## _)

  def architecture(parameter: DitDahA1Parameter) =
    parameter.validateProtection()
    val io = summon[Interface[DitDahA1PmpIO]]
    val physicalBits = parameter.physicalAddressBits
    val wordBits = physicalBits - 2
    val address = io.address.asBits
    val fetchSizes = (if parameter.fetchWords == 4 then Seq(4) else Seq.empty) ++
      (if parameter.enableBurstRefill then Seq(6) else Seq.empty)
    val extraSizes = (fetchSizes ++ (if parameter.enableDataBurstRefill then Seq(6) else Seq.empty)).distinct
    val pageSizes = io.pageSize.toSeq.flatMap { ps =>
      Seq(12, 16, 21, 30).zipWithIndex.map { (shift, index) => (shift, ps === (index + 1).U(3)) }
    }
    def balReduce[T](xs: Seq[T])(op: (T, T) => T): T =
      var cur = xs
      while cur.size > 1 do
        cur = cur.grouped(2).map(g => if g.size == 2 then op(g(0), g(1)) else g(0)).toSeq
      cur.head

    val scalarSize = if pageSizes.isEmpty then true.B else !balReduce(pageSizes.map(_._2))(_ | _)
    val checkEmpty = io.pageSize.nonEmpty || io.permissions.nonEmpty
    val sizeCode = if checkEmpty || extraSizes.nonEmpty then io.size else io.size.asBits.bits(1, 0).asUInt
    val sizes = ((0 to 3) ++ extraSizes).map { shift =>
      (shift, scalarSize & (sizeCode === shift.U(if checkEmpty || extraSizes.nonEmpty then 3 else 2)))
    } ++ pageSizes
    val empty = if checkEmpty then !balReduce(sizes.map(_._2))(_ | _) else false.B
    val nonzeroSizes = sizes.filter(_._1 > 0).map { (shift, selected) =>
      (shift, selected, address.bits(shift - 1, 0) =/= 0.B(shift))
    }

    // Add the inclusive span (2^size - 1) with independent carries. At bit k,
    // a carry requires nonzero low size bits and ones between size and k.
    def addressCarry(bit: Int): Referable[Bool] =
      val lowNonzero = address.bits(bit - 1, 0) =/= 0.B(bit)
      val terms = (empty & lowNonzero) +: nonzeroSizes.map { (shift, selected, lowNonzeroAtSize) =>
        if shift >= bit then selected & lowNonzero
        else selected & lowNonzeroAtSize &
          (address.bits(bit - 1, shift) === ((BigInt(1) << (bit - shift)) - 1).B(bit - shift))
      }
      val carry = balReduce(terms)(_ | _)
      carry & !io.alignedAccess.getOrElse(false.B)

    // A short access carries into the upper word at most once. Compare its
    // upper address before applying that carry.
    val lowWidth = if checkEmpty then wordBits + 1 else math.max(2, sizes.map(_._1).max - 2)
    val startLow = address.bits(lowWidth + 1, 2)
    val lastLow = (2 until lowWidth + 2).reverse.map { bit =>
      val span = balReduce(empty +: sizes.filter(_._1 > bit).map(_._2))(_ | _)
      (address.bit(bit) ^ span ^ addressCarry(bit)).asBits
    }.reduce(_ ## _)
    val highAddress = address.bits(63, physicalBits + 1)
    val startHigh = highAddress =/= 0.B(63 - physicalBits)
    val lastHigh = if checkEmpty then
      empty.?(addressCarry(physicalBits + 1).?(startHigh, highAddress =/= 1.B(63 - physicalBits)),
        startHigh | addressCarry(physicalBits + 1))
    else false.B
    val hasLast = if checkEmpty then !empty | (io.address =/= 0.U(64)) else true.B
    val carryToHigh = addressCarry(lowWidth + 2)

    val maskWidth = wordBits + 1
    val machine = if parameter.enableUserMode then io.privilege === 3.U(2) else true.B
    val points = (0 until parameter.pmpEntries).map { index =>
      io.state.address.asBits.bits((index + 1) * wordBits - 1, index * wordBits)
    }
    val preMasks = (0 until parameter.pmpEntries).map { index =>
      io.state.napotMask.asBits.bits((index + 1) * maskWidth - 1, index * maskWidth)
    }
    val modes = points.indices.map(index => io.state.config.asBits.bits(index * 8 + 7, index * 8))
    val upperWidth = wordBits - lowWidth
    val startUpperShared = if !checkEmpty then address.bits(physicalBits - 1, lowWidth + 2) else 0.B(1)
    val nextUpperShared = if !checkEmpty then
      (startUpperShared.asUInt + 1.U(upperWidth)).asBits.bits(upperWidth - 1, 0)
    else 0.B(1)
    val comparisons = points.indices.map { index =>
      val point = points(index)
      if checkEmpty then
        val matchPoint = 0.B(1) ## point
        val cmpMask = preMasks(index)
        val startBelow = !startHigh & (startLow.asUInt < matchPoint.asUInt)
        val lastBelow = !lastHigh & (lastLow.asUInt < matchPoint.asUInt)
        val startInside = !startHigh & (((startLow ^ matchPoint) & cmpMask) === 0.B(wordBits + 1))
        val lastInside = !lastHigh & (((lastLow ^ matchPoint) & cmpMask) === 0.B(wordBits + 1))
        (startBelow, lastBelow, startInside, lastInside)
      else
        val cmpMask = preMasks(index).bits(wordBits - 1, 0)
        val cmpMaskLo = cmpMask.bits(lowWidth - 1, 0)
        val cmpMaskHi = cmpMask.bits(wordBits - 1, lowWidth)
        val pointLow = point.bits(lowWidth - 1, 0)
        val pointHigh = point.bits(wordBits - 1, lowWidth)
        val startUpper = startUpperShared
        val nextUpper = nextUpperShared
        val startUpperBelow = startUpper.asUInt < pointHigh.asUInt
        val startUpperEqual = startUpper === pointHigh
        val nextUpperEqual = nextUpper === pointHigh
        val lastLowBelow = lastLow.asUInt < pointLow.asUInt
        val startBelow = startUpperBelow | (startUpperEqual & (startLow.asUInt < pointLow.asUInt))
        // For integer upper words U and P, U + 1 < P iff U < P and U + 1 != P.
        val lastBelow = (startUpperBelow & !(carryToHigh & nextUpperEqual & !lastLowBelow)) |
          (!carryToHigh & startUpperEqual & lastLowBelow)
        val startUpperInside = ((startUpper ^ pointHigh) & cmpMaskHi) === 0.B(upperWidth)
        val nextUpperInside = ((nextUpper ^ pointHigh) & cmpMaskHi) === 0.B(upperWidth)
        val startInside = startUpperInside & (((startLow ^ pointLow) & cmpMaskLo) === 0.B(lowWidth))
        val lastInside = carryToHigh.?(nextUpperInside, startUpperInside) & (((lastLow ^ pointLow) & cmpMaskLo) === 0.B(lowWidth))
        (startBelow, lastBelow, startInside, lastInside)
    }
    val entries = points.indices.map { index =>
      val config = modes(index)
      val tor = config.bits(4, 3) === 1.B(2)
      val naturallyAligned = config.bit(4)
      val (startBelow, lastBelow, startInside, lastInside) = comparisons(index)
      // The encoded point is inside the region. Outside it, comparison to the
      // point distinguishes the side of the region without adding a limit.
      val alignedHit = if checkEmpty then (startBelow | startInside) & (!lastBelow | lastInside)
      else startInside | lastInside | (startBelow & !lastBelow)
      val alignedFull = startInside & lastInside
      val torNonempty = io.state.torNonempty.asBits.bit(index)
      val torHit = torNonempty & startBelow & (if index == 0 then true.B else !comparisons(index - 1)._2)
      val torFull = lastBelow & (if index == 0 then true.B else !comparisons(index - 1)._1)
      val hit = (tor & torHit) | (naturallyAligned & alignedHit)
      val full = naturallyAligned.?(alignedFull, torFull)
      val writeAllocLinePerm = if parameter.dCacheWriteAllocate && parameter.dCacheWriteback && parameter.enableDataBurstRefill then
        io.write & (io.size === 6.U(3))
      else false.B
      val permission = io.executeRead.getOrElse(false.B).?(config.bit(0) & config.bit(2), io.management.getOrElse(false.B).?(config.bit(0) | config.bit(1),
        (io.atomic | writeAllocLinePerm).?(config.bit(0) & config.bit(1), io.fetch.?(config.bit(2), io.write.?(config.bit(1), config.bit(0))))))
      val grant = full & ((machine & !config.bit(7)) | permission)
      val pageR = full & ((machine & !config.bit(7)) | config.bit(0))
      val pageRW = full & ((machine & !config.bit(7)) | (config.bit(0) & config.bit(1)))
      val pageRwBits = (pageRW.asBits ## pageR.asBits)
      val (selectedGrant, selectedPerm, selectedPageRw) = if index == points.size - 1 then
        (hit.?(grant, machine), hit.?(config.bits(2, 0), 7.B(3)), hit.?(pageRwBits, (machine.asBits ## machine.asBits)))
      else (grant, config.bits(2, 0), pageRwBits)
      (hit, selectedGrant, selectedPerm, selectedPageRw)
    }
    val (_, grant, permissions, pageRw) = if entries.isEmpty then (false.B, machine, 7.B(3), (machine.asBits ## machine.asBits)) else
      Iterator.iterate(entries) { level =>
        level.grouped(2).map { pair =>
          val (leftHit, leftGrant, leftPermissions, leftPageRw) = pair(0)
          val (rightHit, rightGrant, rightPermissions, rightPageRw) = pair(1)
          (leftHit | rightHit, leftHit.?(leftGrant, rightGrant), leftHit.?(leftPermissions, rightPermissions),
            leftHit.?(leftPageRw, rightPageRw))
        }.toIndexedSeq
      }.drop(Integer.numberOfTrailingZeros(parameter.pmpEntries)).next().head
    io.permissions.foreach(_ := hasLast.?(permissions, 7.B(3)).asUInt)
    val pageCheck = io.pageSize.map(_ =/= 0.U(3)).getOrElse(false.B)
    val fetchSize = fetchSizes.map(size => io.size === size.U(3)).reduceOption(_ | _).getOrElse(false.B)
    val dataLine = if parameter.enableDataBurstRefill then
      !io.fetch & ((parameter.dCacheWriteAllocate && parameter.dCacheWriteback).B | !io.write) & !io.atomic & (io.size === 6.U(3))
    else false.B
    val positiveFits = !startHigh & !address.bit(physicalBits) & !addressCarry(physicalBits)
    val fits = if checkEmpty then empty.?(io.address <= (BigInt(1) << physicalBits).U(64), positiveFits) else positiveFits
    val range = fits & (pageCheck | (io.size <= 3.U(3)) | (io.fetch & !io.write & !io.atomic & fetchSize) | dataLine)
    io.allowed := hasLast.?(grant, machine) & range
    io.pageRwAllowed.foreach(_ := (hasLast & range).?(pageRw, 0.B(2)).asUInt)
    io.vectorEntries.foreach { encoded =>
      val decisions = entries.reverse.map { (hit, grant, _, _) => hit.asBits ## grant.asBits }
      encoded := decisions.reduce(_ ## _) ## hasLast.asBits ## machine.asBits ## range.asBits
    }
