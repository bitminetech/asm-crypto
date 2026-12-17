import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Install

set_option autoImplicit false
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge

inductive Phase where
  | commit
  | index
  | proof
  | cell
  deriving DecidableEq

namespace Phase

def count (q : Request) : Phase → Nat
  | .commit => q.m
  | _ => q.n

def filled (q : Request) (i : Nat) : Phase → Nat
  | .commit => i
  | _ => q.m

theorem fits {b : Buffers} {q : Request} (p : Phase) (v : b.Valid q) :
    p.count q < 2^64 := by
  have := v.commitments.bound
  have := v.commitmentIndices.bound
  cases p <;> simp only [count] <;> omega

theorem test {b : Buffers} {q : Request} {i : Nat} (p : Phase) (v : b.Valid q)
    (bound : i ≤ p.count q) :
    (BitVec.ofNat 64 i).toNat < (BitVec.ofNat 64 (p.count q)).toNat ↔ i < p.count q := by
  have h := p.fits v
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (lt_of_le_of_lt bound h),Nat.mod_eq_of_lt h]

theorem advance {b : Buffers} {q : Request} {i : Nat} (p : Phase) (v : b.Valid q)
    (bound : i < p.count q) :
    (BitVec.ofNat 64 i + 1#64).toNat = i+1 := by
  have h := p.fits v
  rw [show 1#64 = BitVec.ofNat 64 1 from rfl,← BitVec.ofNat_add,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]

theorem end_filled (p : Phase) (q : Request) :
    p.filled q (p.count q) = q.m := by cases p <;> rfl

#print axioms test
#print axioms advance
end Phase
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge
