// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*

class DitDahA1PmpIO(parameter: DitDahA1Parameter) extends HWBundle(parameter):
  val state = Flipped(new PmpState(parameter))
  val address = Flipped(UInt(64))
  val size = Flipped(UInt(3))
  val pageSize = Option.when(parameter.enableTranslation && parameter.iCacheBytes != 0)(Flipped(UInt(3)))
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
  val permissions = Option.when(parameter.enableZicboz || parameter.enableZicbom)(Aligned(UInt(3)))

@generator
object DitDahA1Pmp extends Generator[DitDahA1Parameter, DitDahA1UnitLayers, DitDahA1PmpIO, DitDahA1UnitProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1Pmp"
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

    // On a NAPOT match, differences in the word are permitted through the
    // first zero of the point, inclusive, and nowhere above that zero.
    def maskedEqual(a: Referable[Bits], point: Referable[Bits], low: Int, high: Int, napot: Referable[Bool]): Referable[Bool] =
      balReduce((low to high by 3).map { lo =>
        val hi = math.min(lo + 2, high)
        val x = a.bits(hi - low, lo - low)
        val p = point.bits(hi, lo)
        val width = hi - lo + 1
        val mask = (0 until width).reverse.map { k =>
          if k == 0 then true.B
          else p.bits(k - 1, 0) === ((1 << k) - 1).B(k)
        }.map[Referable[Bits]](_.asBits).reduce(_ ## _)
        val prefix = if lo == 0 then napot else napot & (point.bits(lo - 1, 0) === ((BigInt(1) << lo) - 1).B(lo))
        (x === p) | (prefix & (((x ^ p) & ~mask) === 0.B(width)))
      })(_ & _)

    def less(a: Referable[Bits], b: Referable[Bits]): Referable[Bool] =
      balReduce((0 until wordBits by 3).map { low =>
        val high = math.min(low + 2, wordBits - 1)
        val lower = a.bits(high, low).asUInt < b.bits(high, low).asUInt
        if high == wordBits - 1 then lower
        else lower & (a.bits(wordBits - 1, high + 1) === b.bits(wordBits - 1, high + 1))
      })(_ | _)

    val machine = if parameter.enableUserMode then io.privilege === 3.U(2) else true.B
    val points = (0 until parameter.pmpEntries).map { index =>
      io.state.address.asBits.bits((index + 1) * wordBits - 1, index * wordBits)
    }
    val modes = points.indices.map(index => io.state.config.asBits.bits(index * 8 + 7, index * 8))
    val upperWidth = wordBits - lowWidth
    val startUpperShared = if !checkEmpty then address.bits(physicalBits - 1, lowWidth + 2) else 0.B(1)
    val nextUpperShared = if !checkEmpty then
      (startUpperShared.asUInt + 1.U(upperWidth)).asBits.bits(upperWidth - 1, 0)
    else 0.B(1)
    val comparisons = points.zip(modes).map { (point, config) =>
      val napot = config.bit(3)
      if checkEmpty then
        val matchPoint = 0.B(1) ## point
        val startBelow = !startHigh & (startLow.asUInt < matchPoint.asUInt)
        val lastBelow = !lastHigh & (lastLow.asUInt < matchPoint.asUInt)
        val startInside = !startHigh & maskedEqual(startLow, matchPoint, 0, wordBits, napot)
        val lastInside = !lastHigh & maskedEqual(lastLow, matchPoint, 0, wordBits, napot)
        (startBelow, lastBelow, startInside, lastInside)
      else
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
        val startUpperInside = maskedEqual(startUpper, point, lowWidth, wordBits - 1, napot)
        val nextUpperInside = maskedEqual(nextUpper, point, lowWidth, wordBits - 1, napot)
        val startInside = startUpperInside & maskedEqual(startLow, point, 0, lowWidth - 1, napot)
        val lastInside = carryToHigh.?(nextUpperInside, startUpperInside) & maskedEqual(lastLow, point, 0, lowWidth - 1, napot)
        (startBelow, lastBelow, startInside, lastInside)
    }
    val entries = points.indices.map { index =>
      val config = modes(index)
      val tor = config.bits(4, 3) === 1.B(2)
      val naturallyAligned = config.bit(4)
      val point = points(index)
      val (startBelow, lastBelow, startInside, lastInside) = comparisons(index)
      // The encoded point is inside the region. Outside it, comparison to the
      // point distinguishes the side of the region without adding a limit.
      val alignedHit = if checkEmpty then (startBelow | startInside) & (!lastBelow | lastInside)
      else startInside | lastInside | (startBelow & !lastBelow)
      val alignedFull = startInside & lastInside
      val torNonempty = if index == 0 then point =/= 0.B(wordBits) else less(points(index - 1), point)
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
      val (selectedGrant, selectedPerm) = if index == points.size - 1 then
        (hit.?(grant, machine), hit.?(config.bits(2, 0), 7.B(3)))
      else (grant, config.bits(2, 0))
      (hit, selectedGrant, selectedPerm)
    }
    val (_, grant, permissions) = if entries.isEmpty then (false.B, machine, 7.B(3)) else
      Iterator.iterate(entries) { level =>
        level.grouped(2).map { pair =>
          val (leftHit, leftGrant, leftPermissions) = pair(0)
          val (rightHit, rightGrant, rightPermissions) = pair(1)
          (leftHit | rightHit, leftHit.?(leftGrant, rightGrant), leftHit.?(leftPermissions, rightPermissions))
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
    io.vectorEntries.foreach { encoded =>
      val decisions = entries.reverse.map { (hit, grant, _) => hit.asBits ## grant.asBits }
      encoded := decisions.reduce(_ ## _) ## hasLast.asBits ## machine.asBits ## range.asBits
    }
