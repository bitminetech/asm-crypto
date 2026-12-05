import Proofs.BlsFp2Square.RISCVLayout
import Proofs.BlsFp2Square.RISCVScalarRegisters

namespace Crypto.BlsFp2Square.RISCV64

open Crypto.RISCV64 (CPU Addr Access Memory)
open Crypto.Baseline (Region)
open Crypto.BlsFp2Mul (fieldRegion coeff_valid coefficientAddress)
open Crypto.BlsFp2Square.ARM64 (Window Destination Left Right actual_windows)

theorem leaf_stack_base {start curr : CPU} (site : Site)
    (ready : CallReady site start curr) (ptrs : Pointers start curr) :
    Crypto.Kzg.FrMul.RISCV64.savedStack (actualEntry site curr) = (layout start).leafSpill.base := by
  rw [Crypto.Kzg.FrMul.RISCV64.savedStack, ready.stack, ptrs.scratch]
  change (start.reg 2 - 304#64) - 80#64 = start.reg 2 - 384#64 + 0#64
  bv_omega

theorem mul_footprints {base : Addr} (c : Invocation base) {curr : CPU} (site : Site)
    (op : site.op = .multiply) (args : CallReady site c.cpu curr) (ptrs : Pointers c.cpu curr) :
    Crypto.BlsFpMul.RISCV64.Footprints (actualEntry site curr) := by
  have stackEq : Crypto.Kzg.FrMul.RISCV64.stackRegion (actualEntry site curr) = (layout c.cpu).leafSpill := by
    change (⟨Crypto.Kzg.FrMul.RISCV64.savedStack (actualEntry site curr), 80⟩ : Region) = _
    rw [leaf_stack_base site args ptrs]
    rfl
  have pool : Crypto.BlsFpMul.RISCV64.constantRegion (actualEntry site curr) = constants c.cpu := by
    unfold Crypto.BlsFpMul.RISCV64.constantRegion Crypto.BlsFpMul.RISCV64.poolAddress
    rw [args.callee, op, operationImage, ← (exact_constants c.cpu).2.2]
    rfl
  have w := actual_windows (layout c.cpu) site
  have dst := args.destination.trans ((ptrs.resolve _).trans w.1)
  have srcA := args.left.trans ((ptrs.resolve _).trans w.2.1)
  have srcB := args.right.trans ((ptrs.resolve _).trans w.2.2)
  refine ⟨stackEq.symm ▸ spill_valid c, ?_, ?_, ?_, pool.symm ▸ c.constantValid, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (fieldRegion ((actualEntry site curr).reg 10)).Valid
    rw [dst]; exact known_field c (Destination site)
  · change (fieldRegion ((actualEntry site curr).reg 11)).Valid
    rw [srcA]; exact known_field c (Left site)
  · change (fieldRegion ((actualEntry site curr).reg 12)).Valid
    rw [srcB]; exact known_field c (Right site)
  · rw [stackEq]
    change (layout c.cpu).leafSpill.Disjoint (fieldRegion ((actualEntry site curr).reg 10))
    rw [dst]; exact spill_disjoint c (Destination site)
  · rw [stackEq]
    change (layout c.cpu).leafSpill.Disjoint (fieldRegion ((actualEntry site curr).reg 11))
    rw [srcA]; exact spill_disjoint c (Left site)
  · rw [stackEq]
    change (layout c.cpu).leafSpill.Disjoint (fieldRegion ((actualEntry site curr).reg 12))
    rw [srcB]; exact spill_disjoint c (Right site)
  · rw [stackEq, pool]
    exact fun p both => c.stackSepPool p ⟨spill_inside c p both.1, both.2⟩
  · change (actualEntry site curr).reg 10 = (actualEntry site curr).reg 11 ∨
      (fieldRegion ((actualEntry site curr).reg 10)).Disjoint (fieldRegion ((actualEntry site curr).reg 11))
    rw [dst, srcA]
    have v := (layout_valid c)
    cases site <;> simp only [Site.op, reduceCtorEq] at op
    · exact Or.inr (Crypto.BlsFp2Mul.scratch_vs_coefficient v.asMul _ v.input v.inputApart 2 0)
    · exact Or.inr (fun p h => Crypto.BlsFp2Mul.scratch_vs_coefficient v.asMul _ v.output v.outputApart 0 0 p h.symm)
  · change (actualEntry site curr).reg 10 = (actualEntry site curr).reg 12 ∨
      (fieldRegion ((actualEntry site curr).reg 10)).Disjoint (fieldRegion ((actualEntry site curr).reg 12))
    rw [dst, srcB]
    have v := (layout_valid c)
    cases site <;> simp only [Site.op, reduceCtorEq] at op
    · exact Or.inr (Crypto.BlsFp2Mul.scratch_vs_coefficient v.asMul _ v.input v.inputApart 2 1)
    · exact Or.inr (fun p h => Crypto.BlsFp2Mul.scratch_vs_coefficient v.asMul _ v.output v.outputApart 1 0 p h.symm)

private theorem coefficient_read {s t : CPU} (h : Permissions s t) (i : Fin 2)
    (off : Nat) (aligned : off % 8 = 0) (fits : off + 8 ≤ 48) :
    (Access.read (coefficientAddress (layout s).input i + BitVec.ofNat 64 off) .double).permitted t.mem = true := by
  rw [coefficientAddress, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.source (48 * i.val + off) (by omega) (by change _ ≤ 96; have := i.isLt; omega)

private theorem scratch_read {s t : CPU} (h : Permissions s t) (i : Fin 4)
    (off : Nat) (aligned : off % 8 = 0) (fits : off + 8 ≤ 48) :
    (Access.read (scratchAddress (layout s) i + BitVec.ofNat 64 off) .double).permitted t.mem = true := by
  change (Access.read ((layout s).scratch + BitVec.ofNat 64 (48 * i.val) + BitVec.ofNat 64 off) .double).permitted t.mem = true
  rw [wrapper_offset, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc,
    ← show BitVec.ofNat 64 80 = 80#64 from rfl, ← BitVec.ofNat_add]
  exact h.stackRead _ (by omega) (by change _ ≤ 384; have := i.isLt; omega)

private theorem scratch_write {s t : CPU} (h : Permissions s t) (i : Fin 4)
    (off : Nat) (aligned : off % 8 = 0) (fits : off + 8 ≤ 48) :
    (Access.write (scratchAddress (layout s) i + BitVec.ofNat 64 off) .double).permitted t.mem = true := by
  change (Access.write ((layout s).scratch + BitVec.ofNat 64 (48 * i.val) + BitVec.ofNat 64 off) .double).permitted t.mem = true
  rw [wrapper_offset, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc,
    ← show BitVec.ofNat 64 80 = 80#64 from rfl, ← BitVec.ofNat_add]
  exact h.stackWrite _ (by omega) (by change _ ≤ 384; have := i.isLt; omega)

private theorem coefficient_write {s t : CPU} (h : Permissions s t) (i : Fin 2)
    (off : Nat) (aligned : off % 8 = 0) (fits : off + 8 ≤ 48) :
    (Access.write (coefficientAddress (layout s).output i + BitVec.ofNat 64 off) .double).permitted t.mem = true := by
  rw [coefficientAddress, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.result (48 * i.val + off) (by omega) (by change _ ≤ 96; have := i.isLt; omega)

theorem operand_windows {s t : CPU} (allowed : Permissions s t) (site : Site)
    (off : Nat) (aligned : off % 8 = 0) (fits : off+8 ≤ 48) :
    (Access.read ((layout s).resolve site.arguments.left + BitVec.ofNat 64 off) .double).permitted t.mem = true ∧
    (Access.read ((layout s).resolve site.arguments.right + BitVec.ofNat 64 off) .double).permitted t.mem = true := by
  have w := actual_windows (layout s) site
  rw [w.2.1, w.2.2]
  have source (i : Fin 2) := coefficient_read allowed i off aligned fits
  have scratch (i : Fin 4) := scratch_read allowed i off aligned fits
  cases site
  · exact ⟨source 0, source 1⟩
  · exact ⟨source 0, source 1⟩
  · exact ⟨source 0, source 1⟩
  · exact ⟨scratch 0, scratch 1⟩
  · exact ⟨scratch 2, scratch 2⟩

theorem result_window {s t : CPU} (allowed : Permissions s t) (site : Site)
    (off : Nat) (aligned : off % 8 = 0) (fits : off+8 ≤ 48) :
    (Access.write ((layout s).resolve site.arguments.result + BitVec.ofNat 64 off) .double).permitted t.mem = true := by
  rw [(actual_windows (layout s) site).1]
  have scratch (i : Fin 4) := scratch_write allowed i off aligned fits
  have result (i : Fin 2) := coefficient_write allowed i off aligned fits
  cases site
  · exact scratch 0
  · exact scratch 1
  · exact scratch 2
  · exact result 0
  · exact result 1

end Crypto.BlsFp2Square.RISCV64
