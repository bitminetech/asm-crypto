import Proofs.BlsFp2Mul.RISCVLayout
import Proofs.BlsFp2Mul.RISCVScalarRegisters

namespace Crypto.BlsFp2Mul.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (Region)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

theorem child_region (s : CPU) : childSpill s = slice (stack s) 0 80 := by
  simp [childSpill, slice]

theorem child_in_stack {base : Addr} (c : Invocation base) (p : Addr) :
    (childSpill c.cpu).Contains p → (stack c.cpu).Contains p := by
  rw [child_region]
  exact slice_inside _ 0 80 c.stackValid (by change _ ≤ 384; decide) (by decide) _

theorem child_apart_work {base : Addr} (c : Invocation base) :
    (childSpill c.cpu).Disjoint (wrapperSlot c.cpu) := by
  rw [child_region, wrapper_region]
  exact slices_disjoint _ _ _ _ _ c.stackValid (by decide) (by change _ ≤ 384; decide) (by decide) (by decide)

private theorem child_apart_input {base : Addr} (c : Invocation base) (p : Addr) (good : (pairRegion p).Valid)
    (apart : (stack c.cpu).Disjoint (pairRegion p)) (i : Fin 2) :
    (childSpill c.cpu).Disjoint (fieldRegion (coefficientAddress p i)) :=
  fun q both => apart q ⟨child_in_stack c q both.1, coeff_inside _ good i q both.2⟩

theorem child_apart_slot {base : Addr} (c : Invocation base) (i : Fin 4) :
    (childSpill c.cpu).Disjoint (fieldRegion (slotAddress (layout c.cpu) i)) :=
  fun q both => child_apart_work c q ⟨both.1, slot_inside (layout_valid c) i q both.2⟩

theorem leaf_stack_base {start curr : CPU} (site : CallSite)
    (ready : CallReady site start curr) (ptrs : Pointers start curr) :
    Crypto.Kzg.FrMul.RISCV64.savedStack (actualEntry site curr) = (childSpill start).base := by
  rw [Crypto.Kzg.FrMul.RISCV64.savedStack, ready.stack, ptrs.work]
  change (start.reg 2 - 304#64) - 80#64 = start.reg 2 - 384#64
  bv_omega

private theorem child_valid {base : Addr} (c : Invocation base) : (childSpill c.cpu).Valid := by
  rw [child_region]
  exact slice_valid _ _ _ c.stackValid (by change _ ≤ 384; decide) (by decide)

theorem mul_footprints {base : Addr} (c : Invocation base) {curr : CPU} (site : CallSite)
    (op : site.operation = .multiply) (args : CallReady site c.cpu curr) (ptrs : Pointers c.cpu curr) :
    Crypto.BlsFpMul.RISCV64.Footprints (actualEntry site curr) := by
  have stackEq : Crypto.Kzg.FrMul.RISCV64.stackRegion (actualEntry site curr) = childSpill c.cpu := by
    change (⟨Crypto.Kzg.FrMul.RISCV64.savedStack (actualEntry site curr), 80⟩ : Region) = _
    rw [leaf_stack_base site args ptrs]
    rfl
  have pool : Crypto.BlsFpMul.RISCV64.constantRegion (actualEntry site curr) = constants c.cpu := by
    unfold Crypto.BlsFpMul.RISCV64.constantRegion Crypto.BlsFpMul.RISCV64.poolAddress
    rw [args.callee, op, operationImage, ← (exact_constants c.cpu).2.2]
    rfl
  have dst : (actualEntry site curr).reg 10 = (layout c.cpu).resolve site.arguments.destination :=
    args.destination.trans (ptrs.resolve _)
  have srcA : (actualEntry site curr).reg 11 = (layout c.cpu).resolve site.arguments.left :=
    args.left.trans (ptrs.resolve _)
  have srcB : (actualEntry site curr).reg 12 = (layout c.cpu).resolve site.arguments.right :=
    args.right.trans (ptrs.resolve _)
  have valid := layout_valid c
  refine ⟨stackEq.symm ▸ child_valid c, ?_, ?_, ?_, pool.symm ▸ c.constantValid, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (fieldRegion ((actualEntry site curr).reg 10)).Valid
    rw [dst]
    cases site <;> simp only [CallSite.operation, reduceCtorEq] at op
    · exact slot_valid valid 0
    · exact slot_valid valid 1
    · exact slot_valid valid 2
  · change (fieldRegion ((actualEntry site curr).reg 11)).Valid
    rw [srcA]
    cases site <;> simp only [CallSite.operation, reduceCtorEq] at op
    · exact coeff_valid _ valid.inputA 0
    · exact coeff_valid _ valid.inputA 1
    · exact slot_valid valid 2
  · change (fieldRegion ((actualEntry site curr).reg 12)).Valid
    rw [srcB]
    cases site <;> simp only [CallSite.operation, reduceCtorEq] at op
    · exact coeff_valid _ valid.inputB 0
    · exact coeff_valid _ valid.inputB 1
    · exact slot_valid valid 3
  · rw [stackEq]
    change (childSpill c.cpu).Disjoint (fieldRegion ((actualEntry site curr).reg 10))
    rw [dst]
    cases site <;> simp only [CallSite.operation, reduceCtorEq] at op
    · exact child_apart_slot c 0
    · exact child_apart_slot c 1
    · exact child_apart_slot c 2
  · rw [stackEq]
    change (childSpill c.cpu).Disjoint (fieldRegion ((actualEntry site curr).reg 11))
    rw [srcA]
    cases site <;> simp only [CallSite.operation, reduceCtorEq] at op
    · exact child_apart_input c _ valid.inputA c.stackSepLeft 0
    · exact child_apart_input c _ valid.inputA c.stackSepLeft 1
    · exact child_apart_slot c 2
  · rw [stackEq]
    change (childSpill c.cpu).Disjoint (fieldRegion ((actualEntry site curr).reg 12))
    rw [srcB]
    cases site <;> simp only [CallSite.operation, reduceCtorEq] at op
    · exact child_apart_input c _ valid.inputB c.stackSepRight 0
    · exact child_apart_input c _ valid.inputB c.stackSepRight 1
    · exact child_apart_slot c 3
  · rw [stackEq, pool]
    exact fun p both => c.stackSepPool p ⟨child_in_stack c p both.1, both.2⟩
  · change (actualEntry site curr).reg 10 = (actualEntry site curr).reg 11 ∨
      (fieldRegion ((actualEntry site curr).reg 10)).Disjoint (fieldRegion ((actualEntry site curr).reg 11))
    rw [dst, srcA]
    cases site <;> simp only [CallSite.operation, reduceCtorEq] at op
    · exact Or.inr (scratch_vs_coefficient valid _ valid.inputA valid.separateA 0 0)
    · exact Or.inr (scratch_vs_coefficient valid _ valid.inputA valid.separateA 1 1)
    · exact Or.inl rfl
  · change (actualEntry site curr).reg 10 = (actualEntry site curr).reg 12 ∨
      (fieldRegion ((actualEntry site curr).reg 10)).Disjoint (fieldRegion ((actualEntry site curr).reg 12))
    rw [dst, srcB]
    cases site <;> simp only [CallSite.operation, reduceCtorEq] at op
    · exact Or.inr (scratch_vs_coefficient valid _ valid.inputB valid.separateB 0 0)
    · exact Or.inr (scratch_vs_coefficient valid _ valid.inputB valid.separateB 1 1)
    · exact Or.inr (slots_separate valid 2 3 (by decide))

end Crypto.BlsFp2Mul.RISCV64
