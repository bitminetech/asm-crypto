import Proofs.KzgVerifyBlobKzgProofBatch.StackSlots

set_option autoImplicit false
namespace Crypto.Kzg.VerifyCellKzgProofBatch.SearchSlots

open Crypto.Kzg.VerifyBlobKzgProofBatch.StackSlots (same other)
open Crypto.Baseline (Address)

def step (m : Arm64.Memory) (sp : Address) (j : Nat) :=
  m.write64 (sp + 96#64) (BitVec.ofNat 64 j)

theorem updated (m : Arm64.Memory) (sp : Address) (j : Nat) :
    (step m sp j).read64 (sp + 96#64) = BitVec.ofNat 64 j :=
  same _ _ _

theorem preserved (m : Arm64.Memory) (sp : Address) (j : Nat)
    (a : Address) (lo : a.toNat ≤ 88 ∨ a.toNat ≥ 104 ∧ a.toNat ≤ 2^64 - 8) :
    (step m sp j).read64 (sp + a) = m.read64 (sp + a) := by
  apply other
  intro i
  have small : (BitVec.ofNat 64 i.val).toNat = i.val := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_sub,BitVec.toNat_add]
  have below : a.toNat + (BitVec.ofNat 64 i.val).toNat < 2^64 := by omega
  rw [Nat.mod_eq_of_lt below]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

#print axioms updated
#print axioms preserved
end Crypto.Kzg.VerifyCellKzgProofBatch.SearchSlots
