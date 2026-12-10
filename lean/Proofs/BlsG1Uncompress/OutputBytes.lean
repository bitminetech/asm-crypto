import Proofs.BlsG1Uncompress.ARMBytes

namespace Crypto.BlsG1Uncompress

open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (copyWords copied_word)

/-- Copying the three coordinates preserves each coordinate's six limbs. -/
theorem copied_coordinates (m : Arm64.Memory) (dst src : BitVec 64) (coordinate : Fin 3) :
    readWords (copyWords m dst src 18) (dst + BitVec.ofNat 64 (48 * coordinate.val)) =
      readWords m (src + BitVec.ofNat 64 (48 * coordinate.val)) := by
  have w0 := copied_word m dst src 18 0 (by decide) (by decide)
  have w1 := copied_word m dst src 18 1 (by decide) (by decide)
  have w2 := copied_word m dst src 18 2 (by decide) (by decide)
  have w3 := copied_word m dst src 18 3 (by decide) (by decide)
  have w4 := copied_word m dst src 18 4 (by decide) (by decide)
  have w5 := copied_word m dst src 18 5 (by decide) (by decide)
  have w6 := copied_word m dst src 18 6 (by decide) (by decide)
  have w7 := copied_word m dst src 18 7 (by decide) (by decide)
  have w8 := copied_word m dst src 18 8 (by decide) (by decide)
  have w9 := copied_word m dst src 18 9 (by decide) (by decide)
  have w10 := copied_word m dst src 18 10 (by decide) (by decide)
  have w11 := copied_word m dst src 18 11 (by decide) (by decide)
  have w12 := copied_word m dst src 18 12 (by decide) (by decide)
  have w13 := copied_word m dst src 18 13 (by decide) (by decide)
  have w14 := copied_word m dst src 18 14 (by decide) (by decide)
  have w15 := copied_word m dst src 18 15 (by decide) (by decide)
  have w16 := copied_word m dst src 18 16 (by decide) (by decide)
  have w17 := copied_word m dst src 18 17 (by decide) (by decide)
  have w0' : (copyWords m dst src 18).read64 dst = m.read64 src := by simpa using w0
  fin_cases coordinate <;> simp [readWords, BitVec.add_assoc, w0', w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17]

end Crypto.BlsG1Uncompress
