import Proofs.BlsFp2Inverse.RISCVScalarWindows
import Proofs.BlsFpMul.RISCVStandardFrame
import Proofs.BlsFpMul.RISCVStandardGrants

namespace Crypto.BlsFp2Inverse.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpMul.RISCV64.StandardCall (CallGrants Inputs Footprints poolAddress
  load_limbs_outside constantRegion resultRegion leftRegion rightRegion)
open Crypto.Kzg.FrMul.RISCV64 (stackRegion savedStack savedMemory read_outside_stack)

theorem multiply_frame {base : Addr} {c : Invocation base} {s : CPU}
    (stack : s.reg 2 = (layout c.cpu).temporary) :
    stackRegion s = regionSlice (frame c.cpu) 1040 80 := by
  unfold stackRegion savedStack
  rw [stack]
  change (⟨c.cpu.reg 2 - 128#64 - 80#64, 80⟩ : Region) =
    ⟨c.cpu.reg 2 - 1248#64 + 1040#64, 80⟩
  have same (sp : Addr) : sp - 128#64 - 80#64 = sp - 1248#64 + 1040#64 := by bv_omega
  rw [same]

theorem mul_stack_inside {base : Addr} {c : Invocation base} {s : CPU}
    (stack : s.reg 2 = (layout c.cpu).temporary) (p : Addr) (h : (stackRegion s).Contains p) :
    (nestedFrame c.cpu).Contains p := by
  rw [multiply_frame stack] at h
  have same : regionSlice (frame c.cpu) 1040 80 = regionSlice (nestedFrame c.cpu) 1040 80 := by
    change (⟨(frame c.cpu).base + 1040#64, 80⟩ : Region) =
      ⟨(frame c.cpu).base + 0#64 + 1040#64, 80⟩
    rw [BitVec.add_zero]
  rw [same] at h
  exact regionSlice_inside _ _ _ (nested_valid c) (by change 1040 + 80 ≤ 1120; decide) _ h

theorem multiply_pool {base : Addr} {c : Invocation base} {site : Site} {before s : CPU}
    (kind : site.operation = .multiply) (regs : ChildRegisters site base c.cpu before s) :
    poolAddress s = (poolArea base).base := by
  rw [poolAddress, regs.pc, child_target, kind]
  change _ = Crypto.BlsFpInverse.RISCV64.Standard.productAt (inverseAt base) + _
  rw [inverse_product]

theorem multiply_grants {base : Addr} {c : Invocation base} {site : Site} {before s : CPU}
    (kind : site.operation = .multiply) (regs : ChildRegisters site base c.cpu before s)
    (ctx : Context c s) : CallGrants s := by
  have binary : site.operation = .multiply ∨ site.operation = .add := .inl kind
  have slot := binary_sites site binary
  have ptr := binary_operands binary regs
  have spill : savedStack s = (frame c.cpu).base + 1040#64 :=
    congrArg Region.base (multiply_frame ptr.stack)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro off a fit
    rw [ptr.left]
    exact ranged_slot ctx _ (tracked_source site _ slot.1) off a (by rwa [slot_bytes])
  · intro off a fit
    rw [ptr.right]
    exact ranged_slot ctx _ (tracked_source site _ slot.2) off a (by rwa [slot_bytes])
  · intro off a fit
    rw [multiply_pool kind regs]
    exact ranged_pool ctx off a fit
  · intro off a fit
    rw [ptr.result]
    exact ranged_destination ctx _ off a (by rwa [slot_bytes])
  · intro off a fit
    rw [spill, BitVec.add_assoc, ← show BitVec.ofNat 64 1040 = 1040#64 from rfl, ← BitVec.ofNat_add]
    exact ctx.permitted _ (stack_read c _ (by omega) (by change 1040 + off + 8 ≤ 1248; omega))
  · intro off a fit
    rw [spill, BitVec.add_assoc, ← show BitVec.ofNat 64 1040 = 1040#64 from rfl, ← BitVec.ofNat_add]
    exact ctx.permitted _ (stack_write c _ (by omega) (by change 1040 + off + 8 ≤ 1248; omega))

theorem multiply_footprints {base : Addr} {c : Invocation base} {site : Site} {before s : CPU}
    (kind : site.operation = .multiply) (regs : ChildRegisters site base c.cpu before s) : Footprints s := by
  have binary : site.operation = .multiply ∨ site.operation = .add := .inl kind
  have slots := binary_sites site binary
  have p := binary_operands binary regs
  have x := tracked_source site _ slots.1
  have y := tracked_source site _ slots.2
  have z := tracked_destination site
  have l := valid_layout c
  have left : leftRegion s = (leftSlot site).area (layout c.cpu) := by
    unfold leftRegion; rw [p.left]
    generalize leftSlot site = slot
    cases slot <;> rfl
  have right : rightRegion s = (rightSlot site).area (layout c.cpu) := by
    unfold rightRegion; rw [p.right]
    generalize rightSlot site = slot
    cases slot <;> rfl
  have result : resultRegion s = site.destination.area (layout c.cpu) := by
    unfold resultRegion; rw [p.result]
    cases site <;> rfl
  have table : constantRegion s = poolArea base := by
    unfold constantRegion
    rw [multiply_pool kind regs]
    rfl
  have safe (slot : Slot) (known : slot.tracked) :
      (stackRegion s).Disjoint (slot.area (layout c.cpu)) := fun q h =>
    nested_apart c slot known q ⟨mul_stack_inside p.stack q h.1, h.2⟩
  refine ⟨?_, result.symm ▸ slot_valid l _ z, left.symm ▸ slot_valid l _ x, right.symm ▸ slot_valid l _ y,
    table.symm ▸ c.pool.extent, result.symm ▸ safe _ z, left.symm ▸ safe _ x, right.symm ▸ safe _ y, ?_, ?_, ?_⟩
  · rw [multiply_frame p.stack]
    exact regionSlice_valid _ _ _ (frame_valid c) (by change 1040 + 80 ≤ 1248; decide)
  · rw [table]
    intro q h
    exact c.separated q (.inr (nested_inside c q (mul_stack_inside p.stack q h.1))) (.inr (.inl (.inr (.inr (.inl h.2)))))
  · rw [result, left]
    exact child_apart l site _ slots.1
  · rw [result, right]
    exact child_apart l site _ slots.2

theorem multiply_inputs {base : Addr} {c : Invocation base} {site : Site} {before s : CPU}
    (kind : site.operation = .multiply) (regs : ChildRegisters site base c.cpu before s)
    (ctx : Context c s) (right : (readLimbs s.mem (s.reg 11)).value < Crypto.BlsFpNeg.modulus) :
    Inputs s := by
  have foot := multiply_footprints kind regs
  have table : (constantRegion s).base = (poolArea base).base := multiply_pool kind regs
  have read := load_limbs_outside s foot.stack (constantRegion s) foot.constants foot.constantsSeparate
    (by change 48 ≤ 56; decide)
  have word := read_outside_stack s foot.stack (constantRegion s) foot.constants
    foot.constantsSeparate 48 (by change 48 + 8 ≤ 56; decide)
  have operand := load_limbs_outside s foot.stack (rightRegion s) foot.right foot.rightSeparate
    (by change 48 ≤ 48; decide)
  refine ⟨read.trans ?_, word.trans ?_, ?_⟩
  · rw [table]; exact ctx.pool
  · rw [table]; exact ctx.inverse
  · have same := congrArg Crypto.BlsFpNeg.Words.value operand
    exact same.symm ▸ right

end Crypto.BlsFp2Inverse.RISCV64
