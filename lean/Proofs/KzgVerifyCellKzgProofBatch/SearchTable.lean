import Proofs.KzgVerifyCellKzgProofBatch.SearchSeparation

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.SearchSlots
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

variable {sp loc : Address}

theorem Separate.table (h : Separate sp loc) (m : Arm64.Memory) (j : Nat) :
    (step m sp j).read64 loc = m.read64 loc := by
  apply read64_eq_of_cells
  intro i
  apply Crypto.ARM64.Imported.write64_cells_outside
  have stack : sp.toNat + 120 ≤ 2^64 := h.stack
  have word : loc.toNat + 8 ≤ 2^64 := h.word
  have small : (BitVec.ofNat 64 i.val).toNat = i.val := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  let p := loc + BitVec.ofNat 64 i.val
  have here : p.toNat = loc.toNat + i.val := by
    unfold p
    rw [BitVec.toNat_add,small,Nat.mod_eq_of_lt (by omega)]
  have slot : (sp + 96#64).toNat = sp.toNat + 96 := by
    rw [BitVec.toNat_add,show (96#64).toNat = 96 by rfl,Nat.mod_eq_of_lt (by omega)]
  change 8 ≤ (p - (sp + 96#64)).toNat
  rw [BitVec.toNat_sub,slot]
  by_contra miss
  apply h.apart p
  change (sp.toNat ≤ p.toNat ∧ p.toNat < sp.toNat + 120) ∧
    (loc.toNat ≤ p.toNat ∧ p.toNat < loc.toNat + 8)
  omega

#print axioms Separate.table
end Crypto.Kzg.VerifyCellKzgProofBatch.SearchSlots
