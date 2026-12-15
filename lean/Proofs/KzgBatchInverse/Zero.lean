import Proofs.KzgBatchInverse.Request

namespace Crypto.Kzg.BatchInverse
open Crypto.Baseline (Address)
open Crypto.P256.ModAdd (Words B)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

def combined (m : Arm64.Memory) (p : Address) :=
  m.read64 p ||| m.read64 (p + 8#64) ||| m.read64 (p + 16#64) ||| m.read64 (p + 24#64)

theorem combined_zero (m : Arm64.Memory) (p : Address) :
    combined m p = 0#64 ↔ residue m p = 0 := by
  have four (a b c d : BitVec 64) :
      a ||| b ||| c ||| d = 0#64 ↔ (Words.mk a b c d).value = 0 := by
    rw [BitVec.or_eq_zero_iff,BitVec.or_eq_zero_iff,BitVec.or_eq_zero_iff]
    simp only [Words.value,B,Nat.reducePow]
    constructor
    · rintro ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩; rfl
    · intro h
      simp only [← BitVec.toNat_inj, BitVec.toNat_ofNat]
      exact ⟨⟨⟨by omega, by omega⟩,by omega⟩,by omega⟩
  exact four _ _ _ _

theorem scaled (i : Nat) :
    (BitVec.ofNat 64 i <<< 5) = BitVec.ofNat 64 (32*i) := by
  rw [Nat.mul_comm,BitVec.shiftLeft_eq_mul_twoPow,BitVec.ofNat_mul]
  rfl

end Crypto.Kzg.BatchInverse
