import Proofs.KzgFft.Engine

namespace Crypto.Kzg.Fft
open Crypto.P256.ModAdd (Words B)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.BatchInverse (Stored stored_limbs)
open Crypto.P256.ModAdd.ARM64 (writeLimbs)

def topWord (k : Nat) := BitVec.ofNat 64 (2^(63-k))
def halfWords (k : Nat) : Words := ⟨0,0,0,topWord k⟩

theorem half_encoded {k : Nat} (positive : 1 ≤ k) (bound : k < 59) :
    (halfWords k).value = encodeValue (half k) := by
  rw [half_value positive]
  change 0 + B * 0 + B^2 * 0 + B^3 * (topWord k).toNat = _
  rw [topWord,word_nat (pow_fit (by omega)),Nat.mul_zero,Nat.mul_zero,Nat.zero_add,
    show B^3 = 2^192 by decide,← Nat.pow_add]
  congr 1
  omega

theorem high_limb {k : Nat} (bound : k < 59) :
    1#64 <<< ((63#64 - BitVec.ofNat 64 k).toNat % 64) = topWord k := by
  have e : BitVec.ofNat 64 (63-k) + BitVec.ofNat 64 k = 63#64 := by
    rw [← BitVec.ofNat_add,Nat.sub_add_cancel (by omega)]
  rw [← e,BitVec.add_sub_cancel,
    word_nat (by omega),Nat.mod_eq_of_lt (by omega),one_left]
  rfl

theorem high_limb_rv {k : Nat} (bound : k < 59) :
    1#64 <<< ((63#64 - BitVec.ofNat 64 k).setWidth 6).toNat = topWord k := by
  rw [BitVec.toNat_setWidth]
  exact high_limb bound

end Crypto.Kzg.Fft
