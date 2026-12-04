import Proofs.X25519.RISCV64AffineReplay
import Proofs.X25519.RISCV64ReductionReplay
import Proofs.X25519.RISCV64EntryFacts

namespace Crypto.X25519.Ladder.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (Region)
open Crypto.X25519.Add (Words FieldElement modulus)
open Crypto.Ed25519.Freeze.RISCV64 (outputWords)
open Crypto.X25519.Invert (RepresentsInverse)
open Crypto.X25519.Invert.RISCV64 (TableLoaded boundaryEvents fullStack resultRegion)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open EthLib.Base.ByteOrder (ofLE)

theorem InverseArea.outside_slice {s : CPU} (area : InverseArea s) (p : Addr)
    (outside : ¬(inverseArea (s.reg 2)).Contains p) (off count : Nat) (fit : off + count ≤ 752) :
    count ≤ (p - ((inverseArea (s.reg 2)).base + BitVec.ofNat 64 off)).toNat := by
  let whole := inverseArea (s.reg 2)
  let sub := regionSlice whole off count
  apply caller_outside_delta sub (regionSlice_valid whole off count area.valid fit)
  exact fun hit => outside (regionSlice_inside whole off count area.valid fit p hit)

theorem InverseArea.outside_slot {s : CPU} (area : InverseArea s) (p : Addr) (slot : Slot)
    (outside : ¬(inverseArea (s.reg 2)).Contains p) :
    32 ≤ (p - (s.reg 2 + BitVec.ofNat 64 slot.offset)).toNat := by
  rw [← InverseArea.at_slot (s := s) slot]
  exact area.outside_slice p outside (240 + slot.offset) 32 (by cases slot <;> decide)

theorem InverseArea.outside_scratch {s : CPU} (area : InverseArea s) (p : Addr)
    (outside : ¬(inverseArea (s.reg 2)).Contains p) :
    64 ≤ (p - (s.reg 2 - 64#64)).toNat := by
  have shift : (inverseArea (s.reg 2)).base + 176#64 = s.reg 2 - 64#64 := by
    unfold inverseArea
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  rw [← shift]
  exact area.outside_slice p outside 176 64 (by decide)

theorem LoopRun.stack {base : Addr} {k n : Nat} {previous last : Bool} {s out : CPU}
    (path : LoopRun base k n previous s last out) : out.reg 2 = s.reg 2 := by
  induction path with
  | last one => exact one.stack
  | more _ one _ ih => exact ih.trans one.stack

theorem LoopRun.outside {base : Addr} {k n : Nat} {previous last : Bool} {s out : CPU}
    (path : LoopRun base k n previous s last out) (p : Addr)
    (field : ∀ slot : Slot, 32 ≤ (p - (s.reg 2 + BitVec.ofNat 64 slot.offset)).toNat)
    (scratch : 64 ≤ (p - (s.reg 2 - 64#64)).toNat) : out.mem.cells p = s.mem.cells p := by
  induction path with
  | last one => exact one.frame p field scratch
  | more _ one _ ih =>
    exact (ih (by simpa only [one.stack] using field) (by simpa only [one.stack] using scratch)).trans
      (one.frame p field scratch)

theorem InverseCall.destination {base : Addr} {s out : CPU} (ran : InverseCall base s out) :
    out.reg 18 = s.reg 18 := by
  have saved : out.reg 18 = (called inverseSite s).reg 18 := ran.native.saved ⟨3, by decide⟩
  exact saved.trans (call_keeps s inverseSite 18 (by decide))

theorem InverseCall.keeps_outside {base : Addr} {s out : CPU} (ran : InverseCall base s out)
    (pc : s.pc = base + 428#64) (area : InverseArea s) (p : Addr)
    (outside : ¬(inverseArea (s.reg 2)).Contains p) : out.mem.cells p = s.mem.cells p := by
  have effect := call_effect base inverseSite s pc
  have stack : fullStack (called inverseSite s) = regionSlice (inverseArea (s.reg 2)) 0 240 := by
    unfold fullStack Crypto.HMACSHA256.stackRegion regionSlice inverseArea
    rw [show (called inverseSite s).reg 2#5 = s.reg 2 from effect.stack, BitVec.add_zero]
  have dest : resultRegion (called inverseSite s) = regionSlice (inverseArea (s.reg 2)) 720 32 := by
    unfold resultRegion regionSlice inverseArea
    have ptr : (called inverseSite s).reg 10#5 = s.reg 2 + 480#64 := effect.arguments 0 .temp rfl
    rw [ptr, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have untouched := ran.native.outside p
    (fun hit => outside (regionSlice_inside _ 0 240 area.valid (by change 0 + 240 ≤ 752; decide) p (stack ▸ hit)))
    (fun hit => outside (regionSlice_inside _ 720 32 area.valid (by change 720 + 32 ≤ 752; decide) p (dest ▸ hit)))
  rwa [effect.memory] at untouched

structure AffineBody (base : Addr) (s out : CPU) (scalar u : FieldElement) : Prop where
  parts : ∃ ladder swapped inverted product last,
    LoopRun base (decodeScalar scalar) 254 false s last ladder ∧
      SwapPair base 20 21 last (finalMask.step ladder) swapped ∧ InverseCall base swapped inverted ∧
      WorkResult base finalMulSite (.mul .temp .x2 .temp) inverted product ∧
      product = executeWork finalMulSite (.mul .temp .x2 .temp) inverted ∧ out = reduceProduct product
  coordinate : ofLE (outputWords out).bytes = sharedCoordinate scalar u
  pc : out.pc = base + 616#64
  stack : out.reg 2 = s.reg 2
  destination : out.reg 18 = s.reg 18
  frame : ∀ p, ¬(inverseArea (s.reg 2)).Contains p → out.mem.cells p = s.mem.cells p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1700000 in
theorem affine_body {base : Addr} {s : CPU} {scalar u : FieldElement} (align : base.toNat % 8 = 0)
    (entry : LoopHead base (decodeScalar scalar) 254 false s) (initial : Initialized u (fieldImage s))
    (images : NativeImages base s) (area : InverseArea s) (table : TableLoaded (inverseBase base) s.mem) :
    ∃ out, AffineBody base s out scalar u := by
  have even : base.toNat % 2 = 0 := by omega
  obtain ⟨ladder, last, loop, latch, loopSP, bit, loopDst⟩ :=
    run_ladder even (decodeScalar scalar) 254 (by decide) false s entry
  obtain ⟨_, loopPath⟩ := loop.replayed (by decide) entry even images area
  have loopImages := loopPath.images images
  have loopArea := area.keep loopPath loopSP
  obtain ⟨swapped, exchange, swappedFields, swapPC, swapSP, swapDst⟩ :=
    run_final_swaps last latch bit even loopArea.fields_valid
  obtain ⟨_, swapPath⟩ := final_swaps_replayed exchange latch bit even loopImages loopArea
  have swapImages := swapPath.images loopImages
  have swapArea := loopArea.keep swapPath swapSP
  obtain ⟨inverted, _, inverse, invPath⟩ := final_inverse_replayed swapPC align swapImages swapArea
    (table_after (loopPath.append swapPath) table)
  let product := executeWork finalMulSite (.mul .temp .x2 .temp) inverted
  obtain ⟨mul, mulValue⟩ := final_product inverse swapPC even swapArea
  have quotient : RepresentsInverse ((fieldImage ladder).swap last .z2) (fieldImage inverted .temp) := by
    rw [← swappedFields]
    exact inverse.value
  have multiply : Crypto.X25519.Mul.RepresentsProduct ((fieldImage ladder).swap last .x2)
      (fieldImage inverted .temp) (fieldImage product .temp) := by
    rw [← swappedFields]
    exact mulValue
  have projected := loop.refines
  rw [initial.coordinate, initial.points] at projected
  obtain ⟨pc, sp, dst, mem⟩ := reduce_product_frame product
  have productStack : product.reg 2 = s.reg 2 :=
    (mul.saved 2 (by simp [holdsWorkRegister])).trans (inverse.stack.trans (swapSP.trans loopSP))
  refine ⟨reduceProduct product, ⟨ladder, swapped, inverted, product, last, loop, exchange, inverse, mul, rfl, rfl⟩,
    reduced_coordinate projected quotient multiply, ?_, sp.trans productStack, ?_, ?_⟩
  · rw [pc, show product.pc = _ from mul.ret, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · exact dst.trans ((mul.saved 18 (by simp [holdsWorkRegister])).trans
      (inverse.destination.trans (swapDst.trans loopDst)))
  · intro p off
    have loopOutside : ¬(inverseArea (ladder.reg 2)).Contains p := by rwa [loopSP]
    have swapOutside : ¬(inverseArea (swapped.reg 2)).Contains p := by rwa [swapSP, loopSP]
    have invOutside : ¬(inverseArea (inverted.reg 2)).Contains p := by rwa [inverse.stack, swapSP, loopSP]
    have invArea := swapArea.keep invPath inverse.stack
    have fields := loop.outside p (fun j => area.outside_slot p j off) (area.outside_scratch p off)
    have afterSwap : swapped.mem.cells p = ladder.mem.cells p := by
      have maskStack : (finalMask.step ladder).reg 2 = ladder.reg 2 := by
        rw [final_mask ladder last bit]
        simp (config := {decide := true}) [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
      have noChange : (finalMask.step ladder).mem = ladder.mem := rfl
      rw [← noChange]
      apply exchange.frame
      intro j hi
      rw [maskStack] at hi
      exact loopOutside (area_slot_contains loopArea j p hi)
    rw [mem]
    exact (mul.frame p (invArea.outside_slot p .temp invOutside) (invArea.outside_scratch p invOutside)).trans
      ((inverse.keeps_outside swapPC swapArea p swapOutside).trans (afterSwap.trans fields))

end Crypto.X25519.Ladder.RISCV64
