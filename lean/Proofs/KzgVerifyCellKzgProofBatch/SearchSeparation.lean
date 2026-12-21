import Proofs.KzgVerifyCellKzgProofBatch.SearchSlots

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.SearchSlots

open Crypto.Baseline (Address Region)
open Crypto.Kzg.VerifyBlobKzgProofBatch.StackSlots (same other)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

structure Separate (sp loc : Address) : Prop where
  stack : (⟨sp,120⟩ : Region).Valid
  word : (⟨loc,8⟩ : Region).Valid
  apart : (⟨sp,120⟩ : Region).Disjoint ⟨loc,8⟩

variable {sp loc : Address}

theorem Separate.unchanged (h : Separate sp loc) (m : Arm64.Memory) (v a : Address)
    (bound : a.toNat ≤ 112) :
    (m.write64 loc v).read64 (sp+a) = m.read64 (sp+a) := by
  apply read64_eq_of_cells
  intro i
  apply Crypto.ARM64.Imported.write64_cells_outside
  have stack : sp.toNat + 120 ≤ 2^64 := h.stack
  have word : loc.toNat + 8 ≤ 2^64 := h.word
  have small : (BitVec.ofNat 64 i.val).toNat = i.val := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  let p := sp + a + BitVec.ofNat 64 i.val
  have here : p.toNat = sp.toNat + a.toNat + i.val := by
    unfold p
    rw [BitVec.toNat_add,BitVec.toNat_add,small,Nat.mod_eq_of_lt (show sp.toNat + a.toNat < 2^64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  change 8 ≤ (p - loc).toNat
  rw [BitVec.toNat_sub]
  by_contra miss
  apply h.apart p
  change (sp.toNat ≤ p.toNat ∧ p.toNat < sp.toNat + 120) ∧
    (loc.toNat ≤ p.toNat ∧ p.toNat < loc.toNat + 8)
  omega

theorem Separate.afterInsert (h : Separate sp loc) (m : Arm64.Memory) (v n a : Address)
    (choice : a = 8#64 ∨ a = 96#64 ∨ a = 104#64) :
    ((m.write64 loc v).write64 (sp + 88#64) n).read64 (sp+a) = m.read64 (sp+a) := by
  rcases choice with rfl | rfl | rfl <;>
    rw [other _ _ _ _ _ (by decide +kernel),h.unchanged _ _ _ (by decide)]

#print axioms Separate.unchanged
#print axioms Separate.afterInsert
end Crypto.Kzg.VerifyCellKzgProofBatch.SearchSlots
