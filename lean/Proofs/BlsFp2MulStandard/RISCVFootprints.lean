import Proofs.BlsFp2MulStandard.RISCVLayout
import Proofs.BlsFp2MulStandard.RISCVScalarRegisters

namespace Crypto.BlsFp2MulStandard.RISCV64

open Crypto.RISCV64 (CPU Addr Access Memory)
open Crypto.Baseline (Region)
open Crypto.BlsFp2Mul (fieldRegion coeff_valid coefficientAddress)


theorem leaf_stack_base {start curr : CPU} (site : Site)
    (ready : CallReady site start curr) (ptrs : Pointers start curr) :
    Crypto.Kzg.FrMul.RISCV64.savedStack (actualEntry site curr) = (childSpill start).base := by
  rw [Crypto.Kzg.FrMul.RISCV64.savedStack, ready.stack, ptrs.scratch]
  change (start.reg 2 - 224#64) - 80#64 = start.reg 2 - 304#64 + 0#64
  bv_omega

theorem mul_footprints {base : Addr} (c : Invocation base) {curr : CPU} (site : Site)
    (op : site.op = .multiply) (args : CallReady site c.cpu curr) (ptrs : Pointers c.cpu curr) :
    Crypto.BlsFpMul.RISCV64.StandardCall.Footprints (actualEntry site curr) := by
  have stackEq : Crypto.Kzg.FrMul.RISCV64.stackRegion (actualEntry site curr) = childSpill c.cpu := by
    change (⟨Crypto.Kzg.FrMul.RISCV64.savedStack (actualEntry site curr), 80⟩ : Region) = _
    rw [leaf_stack_base site args ptrs]
    rfl
  have pool : Crypto.BlsFpMul.RISCV64.StandardCall.constantRegion (actualEntry site curr) = constants c.cpu .multiply := by
    unfold Crypto.BlsFpMul.RISCV64.StandardCall.constantRegion Crypto.BlsFpMul.RISCV64.StandardCall.poolAddress
    rw [args.callee, op, operationImage, ← (exact_constants c.cpu).2.2]
    rfl
  have dst := args.destination.trans (ptrs.resolve _)
  have srcA := args.left.trans (ptrs.resolve _)
  have srcB := args.right.trans (ptrs.resolve _)
  refine ⟨stackEq.symm ▸ child_valid c, ?_, ?_, ?_, pool.symm ▸ c.constantValid .multiply, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (fieldRegion ((actualEntry site curr).reg 12)).Valid
    rw [dst]; exact result_field c site
  · change (fieldRegion ((actualEntry site curr).reg 10)).Valid
    rw [srcA]; exact (operand_fields c site).1
  · change (fieldRegion ((actualEntry site curr).reg 11)).Valid
    rw [srcB]; exact (operand_fields c site).2
  · rw [stackEq]
    change (childSpill c.cpu).Disjoint (fieldRegion ((actualEntry site curr).reg 12))
    rw [dst]; exact child_apart_destination c site
  · rw [stackEq]
    change (childSpill c.cpu).Disjoint (fieldRegion ((actualEntry site curr).reg 10))
    rw [srcA]; exact (child_apart_operands c site).1
  · rw [stackEq]
    change (childSpill c.cpu).Disjoint (fieldRegion ((actualEntry site curr).reg 11))
    rw [srcB]; exact (child_apart_operands c site).2
  · rw [stackEq, pool]
    exact fun p both => c.stackSepPool .multiply p ⟨child_contained c p both.1, both.2⟩
  · change (fieldRegion ((actualEntry site curr).reg 12)).Disjoint (fieldRegion ((actualEntry site curr).reg 10))
    rw [dst, srcA]
    exact (layout_storage c).fieldSeparate (result_slot site)
      (known_of_tracked (operands_tracked site).1) (by cases site <;> decide)
  · change (fieldRegion ((actualEntry site curr).reg 12)).Disjoint (fieldRegion ((actualEntry site curr).reg 11))
    rw [dst, srcB]
    exact (layout_storage c).fieldSeparate (result_slot site)
      (known_of_tracked (operands_tracked site).2) (by cases site <;> decide)

open Crypto.BlsFp2MulStandard (address)

private theorem window_offset (base : Addr) (off i : Nat) :
    base + BitVec.ofNat 64 i + BitVec.ofNat 64 off = base + BitVec.ofNat 64 (i + off) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem read_slot {s t : CPU} (allowed : Permissions s t) {p : Slot}
    (known : KnownSlot p) (input : ∀ n, p ≠ .result n)
    (off : Nat) (aligned : off % 8 = 0) (fits : off+8 ≤ 48) :
    (Access.read (Crypto.BlsFp2MulStandard.address (layout s) p + BitVec.ofNat 64 off) .double).permitted t.mem = true := by
  cases known with
  | left i =>
    change (Access.read ((leftInput s).base + BitVec.ofNat 64 (48 * Fin.val i) + BitVec.ofNat 64 off) .double).permitted t.mem = true
    rw [window_offset]
    exact allowed.left _ (by omega) (by change _ ≤ 96; have := i.isLt; omega)
  | right i =>
    change (Access.read ((rightInput s).base + BitVec.ofNat 64 (48 * Fin.val i) + BitVec.ofNat 64 off) .double).permitted t.mem = true
    rw [window_offset]
    exact allowed.right _ (by omega) (by change _ ≤ 96; have := i.isLt; omega)
  | temp i =>
    change (Access.read ((layout s).work + BitVec.ofNat 64 (48 * Fin.val i) + BitVec.ofNat 64 off) .double).permitted t.mem = true
    rw [window_offset, scratch_offset, ← show BitVec.ofNat 64 80 = 80#64 from rfl, window_offset]
    exact allowed.stackRead _ (by omega) (by change _ ≤ 304; have := i.isLt; omega)
  | result i => exact False.elim (input _ rfl)

theorem operand_windows {s t : CPU} (allowed : Permissions s t) (site : Site)
    (off : Nat) (aligned : off % 8 = 0) (fits : off+8 ≤ 48) :
    (Access.read (Crypto.BlsFp2MulStandard.address (layout s) site.arguments.left + BitVec.ofNat 64 off) .double).permitted t.mem = true ∧
    (Access.read (Crypto.BlsFp2MulStandard.address (layout s) site.arguments.right + BitVec.ofNat 64 off) .double).permitted t.mem = true := by
  refine ⟨read_slot allowed (known_of_tracked (operands_tracked site).1) ?_ off aligned fits,
    read_slot allowed (known_of_tracked (operands_tracked site).2) ?_ off aligned fits⟩ <;>
    cases site <;> intro n h <;> cases h

theorem result_window {s t : CPU} (allowed : Permissions s t) (site : Site)
    (off : Nat) (aligned : off % 8 = 0) (fits : off+8 ≤ 48) :
    (Access.write (Crypto.BlsFp2MulStandard.address (layout s) site.arguments.result + BitVec.ofNat 64 off) .double).permitted t.mem = true := by
  generalize h : site.arguments.result = p
  have known := h ▸ result_slot site
  cases known with
  | temp i =>
    change (Access.write ((layout s).work + BitVec.ofNat 64 (48 * Fin.val i) + BitVec.ofNat 64 off) .double).permitted t.mem = true
    rw [window_offset, scratch_offset, ← show BitVec.ofNat 64 80 = 80#64 from rfl, window_offset]
    exact allowed.stackWrite _ (by omega) (by change _ ≤ 304; have := i.isLt; omega)
  | result i =>
    change (Access.write ((destination s).base + BitVec.ofNat 64 (48 * Fin.val i) + BitVec.ofNat 64 off) .double).permitted t.mem = true
    rw [window_offset]
    exact allowed.result _ (by omega) (by change _ ≤ 96; have := i.isLt; omega)

end Crypto.BlsFp2MulStandard.RISCV64
