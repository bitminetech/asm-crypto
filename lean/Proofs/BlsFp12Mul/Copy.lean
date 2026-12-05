import Proofs.BlsFp12Mul.Memory

namespace Crypto.BlsFp12Mul

open Crypto.BlsFp6Neg (readFp6 fullRegion)
open Crypto.BlsFp12Conjugate (copyWords copied_outside copiedRegion)

def commit (l : Layout) (m : Arm64.Memory) : Arm64.Memory :=
  copyWords m (l.result + 288#64) (workAt l 2) 36

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3600000 in
theorem commit_value {l : Layout} (valid : l.Valid) (m : Arm64.Memory) :
    values (commit l m) l.result =
      ((readFp6 m l.result).values, (readFp6 m (workAt l 2)).values) := by
  have low : readFp6 (commit l m) l.result = readFp6 m l.result := by
    have first : coefficientAt l.result 0 = l.result := by simp [coefficientAt]
    apply fp6_bytes_agree _ _ (first ▸ coefficient_valid valid.result 0)
    intro p held
    apply copied_outside _ _ _ 36 (coefficient_valid valid.result 1) p
    intro hit
    have lowHeld : (BlsFp12Conjugate.slice (whole l.result) 0 288).Contains p := by
      change (fullRegion (coefficientAt l.result 0)).Contains p
      rw [first]
      exact held
    exact BlsFp12Conjugate.slices_disjoint (whole l.result) 0 288 288 288 valid.result
      (by decide) (by change 288 + 288 ≤ 576; decide) (by decide) (by decide) p ⟨lowHeld, hit⟩
  have high : readFp6 (commit l m) (l.result + 288#64) = readFp6 m (workAt l 2) := by
    rw [Crypto.BlsFp12Conjugate.readFp6_common, Crypto.BlsFp12Conjugate.readFp6_common]
    exact Crypto.BlsFp12Conjugate.copied_fp6 _ _ _
  change ((readFp6 (commit l m) l.result).values, (readFp6 (commit l m) (l.result + 288#64)).values) = _
  rw [low, high]

attribute [local irreducible] copyWords

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1700000 in
theorem commit_outside (l : Layout) (valid : l.Valid) (m : Arm64.Memory) (p : Crypto.X25519.Add.Word)
    (away : ¬(whole l.result).Contains p) : (commit l m).cells p = m.cells p := by
  have validCopy : (copiedRegion (l.result + 288#64) 36).Valid := by
    change (fullRegion (coefficientAt l.result 1)).Valid
    exact coefficient_valid valid.result 1
  have noCopy : ¬(copiedRegion (l.result + 288#64) 36).Contains p := by
    intro hit
    apply away
    have high : (fullRegion (coefficientAt l.result 1)).Contains p := hit
    exact coefficient_inside valid.result 1 p high
  change (copyWords m (l.result + 288#64) (workAt l 2) 36).cells p = m.cells p
  exact copied_outside m (l.result + 288#64) (workAt l 2) 36 validCopy p noCopy

end Crypto.BlsFp12Mul
