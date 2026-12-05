import Proofs.BlsFp2MulFp.RISCVLayout
import Proofs.BlsFpMul.RISCVFrame

namespace Crypto.BlsFp2MulFp.RISCV64

open Crypto.RISCV64 (CPU Addr Access Memory)
open Crypto.Baseline (Region)
open Crypto.BlsFp2Mul (fieldRegion coeff_valid coefficientAddress)
open Crypto.BlsFp2MulFp.ARM64 (Window Destination Left Right)

theorem leaf_stack_base {start curr : CPU} (site : Site)
    (ready : CallReady site start curr) (ptrs : Pointers start curr) :
    Crypto.Kzg.FrMul.RISCV64.savedStack (actualEntry site curr) = (layout start).spill.base := by
  rw [Crypto.Kzg.FrMul.RISCV64.savedStack, ready.stack, ptrs.stack]
  change (start.reg 2 - 112#64) - 80#64 = start.reg 2 - 192#64 + 0#64
  bv_omega

theorem mul_footprints {base : Addr} (c : Invocation base) {curr : CPU} (site : Site)
    (args : CallReady site c.cpu curr) (ptrs : Pointers c.cpu curr) :
    Crypto.BlsFpMul.RISCV64.Footprints (actualEntry site curr) := by
  have stackEq : Crypto.Kzg.FrMul.RISCV64.stackRegion (actualEntry site curr) = (layout c.cpu).spill := by
    change (⟨Crypto.Kzg.FrMul.RISCV64.savedStack (actualEntry site curr), 80⟩ : Region) = _
    rw [leaf_stack_base site args ptrs]
    rfl
  have pool : Crypto.BlsFpMul.RISCV64.constantRegion (actualEntry site curr) = constants c.cpu := by
    unfold Crypto.BlsFpMul.RISCV64.constantRegion Crypto.BlsFpMul.RISCV64.poolAddress
    rw [args.callee, ← exact_constants c.cpu]
    rfl
  have dst := args.destination.trans (ptrs.destination site)
  have srcA := args.left.trans (ptrs.left site)
  have srcB := args.right.trans ptrs.scalar
  refine ⟨stackEq.symm ▸ spill_valid c, ?_, ?_, ?_, pool.symm ▸ c.constantValid, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (fieldRegion ((actualEntry site curr).reg 10)).Valid
    rw [dst]; exact known_field c (Destination site)
  · change (fieldRegion ((actualEntry site curr).reg 11)).Valid
    rw [srcA]; exact known_field c (Left site)
  · change (fieldRegion ((actualEntry site curr).reg 12)).Valid
    rw [srcB]; exact known_field c (Right site)
  · rw [stackEq]
    change (layout c.cpu).spill.Disjoint (fieldRegion ((actualEntry site curr).reg 10))
    rw [dst]; exact spill_disjoint c (Destination site)
  · rw [stackEq]
    change (layout c.cpu).spill.Disjoint (fieldRegion ((actualEntry site curr).reg 11))
    rw [srcA]; exact spill_disjoint c (Left site)
  · rw [stackEq]
    change (layout c.cpu).spill.Disjoint (fieldRegion ((actualEntry site curr).reg 12))
    rw [srcB]; exact spill_disjoint c (Right site)
  · rw [stackEq, pool]
    exact fun p both => c.stackSepPool p ⟨spill_inside c p both.1, both.2⟩
  · change (actualEntry site curr).reg 10 = (actualEntry site curr).reg 11 ∨
      (fieldRegion ((actualEntry site curr).reg 10)).Disjoint (fieldRegion ((actualEntry site curr).reg 11))
    rw [dst, srcA]
    cases c.inputAlias with
    | inl aliased =>
      apply Or.inl
      change coefficientAddress (layout c.cpu).output site.index =
        coefficientAddress (layout c.cpu).input site.index
      exact congrArg (fun base => coefficientAddress base site.index) aliased
    | inr separate =>
      apply Or.inr
      exact fun p both => separate p
        ⟨Crypto.BlsFp2Mul.coeff_inside _ c.resultValid site.index p both.1,
          Crypto.BlsFp2Mul.coeff_inside _ c.inputValid site.index p both.2⟩
  · change (actualEntry site curr).reg 10 = (actualEntry site curr).reg 12 ∨
      (fieldRegion ((actualEntry site curr).reg 10)).Disjoint (fieldRegion ((actualEntry site curr).reg 12))
    rw [dst, srcB]
    exact Or.inr (fun p both => c.resultSepScalar p
      ⟨Crypto.BlsFp2Mul.coeff_inside _ c.resultValid site.index p both.1, both.2⟩)

private theorem coefficient_read {s t : CPU} (h : Permissions s t) (i : Fin 2)
    (off : Nat) (aligned : off % 8 = 0) (fits : off + 8 ≤ 48) :
    (Access.read (coefficientAddress (layout s).input i + BitVec.ofNat 64 off) .double).permitted t.mem = true := by
  rw [coefficientAddress, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.source (48 * i.val + off) (by omega) (by change _ ≤ 96; have := i.isLt; omega)

private theorem coefficient_write {s t : CPU} (h : Permissions s t) (i : Fin 2)
    (off : Nat) (aligned : off % 8 = 0) (fits : off + 8 ≤ 48) :
    (Access.write (coefficientAddress (layout s).output i + BitVec.ofNat 64 off) .double).permitted t.mem = true := by
  rw [coefficientAddress, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.result (48 * i.val + off) (by omega) (by change _ ≤ 96; have := i.isLt; omega)

theorem operand_windows {s t : CPU} (allowed : Permissions s t) (site : Site)
    (off : Nat) (aligned : off % 8 = 0) (fits : off+8 ≤ 48) :
    (Access.read ((Left site).base (layout s) + BitVec.ofNat 64 off) .double).permitted t.mem = true ∧
    (Access.read ((Right site).base (layout s) + BitVec.ofNat 64 off) .double).permitted t.mem = true :=
  ⟨coefficient_read allowed site.index off aligned fits, allowed.scalar off aligned fits⟩

theorem result_window {s t : CPU} (allowed : Permissions s t) (site : Site)
    (off : Nat) (aligned : off % 8 = 0) (fits : off+8 ≤ 48) :
    (Access.write ((Destination site).base (layout s) + BitVec.ofNat 64 off) .double).permitted t.mem = true :=
  coefficient_write allowed site.index off aligned fits

end Crypto.BlsFp2MulFp.RISCV64
