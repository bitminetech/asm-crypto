import Proofs.BlsG2Compress.OutputMemory
import Proofs.BlsFp12Conjugate.CopyMemory

namespace Crypto.BlsG2Uncompress

open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (copyWords copied_word)

set_option maxHeartbeats 1600000 in
/-- A point occupies six contiguous 48-byte field coefficients. -/
theorem copied_coordinates (m : Arm64.Memory) (dst src : BitVec 64) (coordinate : Fin 6) :
    readWords (copyWords m dst src 36) (dst + BitVec.ofNat 64 (48 * coordinate.val)) =
      readWords m (src + BitVec.ofNat 64 (48 * coordinate.val)) := by
  have limb (j : Nat) (small : j < 6) :
      (copyWords m dst src 36).read64 (dst + BitVec.ofNat 64 (48 * coordinate.val) + BitVec.ofNat 64 (8 * j)) =
        m.read64 (src + BitVec.ofNat 64 (48 * coordinate.val) + BitVec.ofNat 64 (8 * j)) := by
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
      show 48 * coordinate.val + 8 * j = 8 * (6 * coordinate.val + j) by omega]
    exact copied_word m dst src 36 (6 * coordinate.val + j) (by omega) (by decide)
  generalize copyWords m dst src 36 = out at limb ⊢
  unfold readWords
  congr 1
  · simpa using limb 0 (by decide)
  · exact limb 1 (by decide)
  · exact limb 2 (by decide)
  · exact limb 3 (by decide)
  · exact limb 4 (by decide)
  · exact limb 5 (by decide)

#print axioms copied_coordinates

end Crypto.BlsG2Uncompress
