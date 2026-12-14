import Models.KzgCellChallengeProfiles
import Reference.KzgCellChallenge

set_option autoImplicit false

namespace Crypto.Kzg.CellChallenge

def scratchBytes (m n : Nat) : Nat := 8 + workExtent m n

theorem scratch_size (m n : Nat) : scratchBytes m n = 112 + 48 * m + 2112 * n := by
  unfold scratchBytes workExtent inputExtent
  omega

def scratchWord (m n : BitVec 64) := (m * 48#64 + n * 2112#64) + 112#64

theorem scratch_exact (m n : Nat) (bound : 48 + 48 * m + 2112 * n < 2 ^ 61) :
    (scratchWord (BitVec.ofNat 64 m) (BitVec.ofNat 64 n)).toNat = scratchBytes m n := by
  have exactWord : scratchWord (BitVec.ofNat 64 m) (BitVec.ofNat 64 n) =
      BitVec.ofNat 64 (m * 48 + n * 2112 + 112) := by
    simp only [scratchWord, BitVec.ofNat_add, BitVec.ofNat_mul]
  rw [exactWord, BitVec.toNat_ofNat, scratch_size, Nat.mod_eq_of_lt (by omega)]
  omega

theorem enough_iff (m n : Nat) (capacity : BitVec 64) (bound : 48 + 48 * m + 2112 * n < 2 ^ 61) :
    (scratchWord (BitVec.ofNat 64 m) (BitVec.ofNat 64 n)).toNat ≤ capacity.toNat ↔
      scratchBytes m n ≤ capacity.toNat := by rw [scratch_exact m n bound]

end Crypto.Kzg.CellChallenge
