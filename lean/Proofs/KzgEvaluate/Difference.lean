import Proofs.KzgEvaluate.Search

namespace Crypto.Kzg.Evaluate
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchInverse (residue)

def differences (m : Arm64.Memory) (p q : Address) :=
  (m.read64 p ^^^ m.read64 q) |||
  (m.read64 (p+8#64) ^^^ m.read64 (q+8#64)) |||
  (m.read64 (p+16#64) ^^^ m.read64 (q+16#64)) |||
  (m.read64 (p+24#64) ^^^ m.read64 (q+24#64))

private theorem xor_zero_iff (a b : Address) : a ^^^ b = 0#64 ↔ a = b := by
  constructor
  · intro zero
    have e := congrArg (· ^^^ b) zero
    change (a ^^^ b) ^^^ b = 0#64 ^^^ b at e
    rw [BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero,BitVec.zero_xor] at e
    exact e
  · rintro rfl
    exact BitVec.xor_self

private theorem split_low (a b : Address) (c d : Nat) :
    a.toNat + 2^64 * c = b.toNat + 2^64 * d ↔ a = b ∧ c = d := by
  constructor
  · intro e
    have p : c = d := by omega
    rw [p] at e
    exact ⟨BitVec.eq_of_toNat_eq (Nat.add_right_cancel e),p⟩
  · rintro ⟨rfl,rfl⟩
    rfl

private theorem value_form (a : Words) : a.value =
    a.low.toNat + 2^64 * (a.midLow.toNat + 2^64 * (a.midHigh.toNat + 2^64 * a.high.toNat)) := by
  simp only [Words.value,Crypto.P256.ModAdd.B]
  omega

theorem limbs_equal (a b : Words) : a.value = b.value ↔
    a.low = b.low ∧ a.midLow = b.midLow ∧ a.midHigh = b.midHigh ∧ a.high = b.high := by
  rw [value_form,value_form,split_low,split_low,split_low]
  simp only [BitVec.toNat_inj]

theorem differences_zero (m : Arm64.Memory) (p q : Address) :
    differences m p q = 0#64 ↔ residue m p = residue m q := by
  simp only [residue,limbs_equal,readLimbs,differences,BitVec.or_eq_zero_iff,xor_zero_iff,and_assoc]

end Crypto.Kzg.Evaluate
