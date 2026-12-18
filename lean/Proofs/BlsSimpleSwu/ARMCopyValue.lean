import Proofs.BlsSimpleSwu.ARMCopy
import Proofs.BlsSimpleSwu.ARMWrite

namespace Crypto.BlsSimpleSwu.ARM64

open Crypto.BlsFp12Conjugate (copyWords copied_word)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)

theorem copied_coordinate (m : Arm64.Memory) (dst src : BitVec 64) (n i : Nat) (fits : 6 * i + 6 ≤ n) (short : 8 * n < 2^64) :
    readWords (copyWords m dst src n) (dst + BitVec.ofNat 64 (48 * i)) =
      readWords m (src + BitVec.ofNat 64 (48 * i)) := by
  have limb (j : Nat) (small : j < 6) :
      (copyWords m dst src n).read64 (dst + BitVec.ofNat 64 (48 * i) + BitVec.ofNat 64 (8 * j)) =
        m.read64 (src + BitVec.ofNat 64 (48 * i) + BitVec.ofNat 64 (8 * j)) := by
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
      show 48 * i + 8 * j = 8 * (6 * i + j) by omega]
    exact copied_word m dst src n (6 * i + j) (by omega) short
  generalize copyWords m dst src n = out at limb ⊢
  unfold readWords
  congr 1
  · simpa using limb 0 (by decide)
  · exact limb 1 (by decide)
  · exact limb 2 (by decide)
  · exact limb 3 (by decide)
  · exact limb 4 (by decide)
  · exact limb 5 (by decide)

theorem copied_first (m : Arm64.Memory) (dst src : Address) (n : Nat) (fits : 12 ≤ n) (short : 8 * n < 2^64) :
    readFp2 (copyWords m dst src n) dst = readFp2 m src := by
  have a : readWords (copyWords m dst src n) dst = readWords m src := by
    simpa using copied_coordinate m dst src n 0 (by omega) short
  have b : readWords (copyWords m dst src n) (dst + 48#64) = readWords m (src + 48#64) :=
    copied_coordinate m dst src n 1 fits short
  rw [readFp2, readFp2, a, b]

theorem copied_second (m : Arm64.Memory) (dst src : Address) :
    readFp2 (copyWords m dst src 24) (dst + 96#64) = readFp2 m (src + 96#64) := by
  have a : readWords (copyWords m dst src 24) (dst + 96#64) = readWords m (src + 96#64) :=
    copied_coordinate m dst src 24 2 (by decide) (by decide)
  have b : readWords (copyWords m dst src 24) (dst + 144#64) = readWords m (src + 144#64) :=
    copied_coordinate m dst src 24 3 (by decide) (by decide)
  rw [readFp2, readFp2, a, BitVec.add_assoc, BitVec.add_assoc]
  exact congrArg (fun x => BlsFp2Add.Coefficients.mk (readWords m (src + 96#64)) x) b

#print axioms copied_coordinate
#print axioms copied_first
#print axioms copied_second

end Crypto.BlsSimpleSwu.ARM64
