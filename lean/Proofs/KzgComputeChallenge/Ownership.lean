import Proofs.KzgComputeChallenge.Layout

set_option autoImplicit false
namespace Crypto.Kzg.ComputeChallenge

open Crypto.Baseline (Address Region BorrowScope CallAccess AccessEvent)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice_inside regionSlices_disjoint)

def ownership (b : Buffers) (stack : Region) (fixed : Region → Prop) : BorrowScope where
  shared p := b.input.Contains p ∨ ∃ r, fixed r ∧ r.Contains p
  exclusive p := stack.Contains p ∨ b.scratch.Contains p ∨ b.output.Contains p

structure Allocation (b : Buffers) (stack : Region) (fixed : Region → Prop) : Prop extends b.Valid where
  blobAlignment : b.blob.toNat % 8 = 0
  commitmentAlignment : b.commitment.toNat % 8 = 0
  stackValid : stack.Valid
  stackInput : stack.Disjoint b.input
  stackStorage : stack.Disjoint b.scratch
  stackOutput : stack.Disjoint b.output
  constantsValid : ∀ r, fixed r → r.Valid
  constantsApart : ∀ r, fixed r → ∀ p, (ownership b stack fixed).exclusive p → ¬r.Contains p

variable {b : Buffers} {stack : Region} {fixed : Region → Prop}

theorem Allocation.apart (h : Allocation b stack fixed) (p : Address) :
    (ownership b stack fixed).shared p → ¬(ownership b stack fixed).exclusive p := by
  rintro (input | ⟨r,member,hit⟩) owned
  · rcases owned with st | work | out
    · exact h.stackInput p ⟨st,input⟩
    · exact h.inputScratch p ⟨input,work⟩
    · exact h.inputOutput p ⟨input,out⟩
  · exact h.constantsApart r member p owned hit

theorem stack_child {sp : Address} {budget used depth : Nat} (enough : budget ≤ sp.toNat)
    (fits : used + depth ≤ budget) :
    ∀ p, (stackRegion (sp - BitVec.ofNat 64 used) depth).Contains p → (stackRegion sp budget).Contains p := by
  rw [child_stack _ budget _ _ fits]
  exact regionSlice_inside _ _ _ (stackRegion_valid _ _ enough) (by change _ ≤ budget; omega)

theorem stack_separate {sp : Address} {budget used depth : Nat} (enough : budget ≤ sp.toNat)
    (fits : used + depth ≤ budget) :
    (stackRegion (sp - BitVec.ofNat 64 used) depth).Disjoint (stackRegion sp used) := by
  rw [child_stack _ budget _ _ fits]
  have h := child_stack sp budget 0 used (by omega)
  simp at h
  rw [h]
  exact regionSlices_disjoint _ _ _ _ _ (stackRegion_valid _ _ enough) (by omega)
    (by change _ ≤ budget;omega)

structure Delegated (parent child : BorrowScope) : Prop where
  shared : ∀ p, child.shared p → parent.protected p
  exclusive : ∀ p, child.exclusive p → parent.exclusive p

namespace Delegated
variable {parent child : BorrowScope}
theorem protects (h : Delegated parent child) (p : Address) :
    child.protected p → parent.protected p :=
  fun hit => hit.elim (h.shared p) (fun e => .inr (h.exclusive p e))

theorem widen (h : Delegated parent child) {e : AccessEvent} (safe : CallAccess child e) :
    CallAccess parent e :=
  ⟨fun p a => h.protects p (safe.1 p a),fun p a => h.exclusive p (safe.2.1 p a),safe.2.2⟩
end Delegated

end Crypto.Kzg.ComputeChallenge
