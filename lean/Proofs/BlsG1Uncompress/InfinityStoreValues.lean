import Proofs.BlsG1Uncompress.ARMBytes
import Proofs.BlsFp12Conjugate.Fp6Memory

namespace Crypto.BlsG1Uncompress

open Crypto.Baseline (Region)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords copied_outside words_agree)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_word)
open Crypto.ARM64.Imported (caller_outside_delta)
open EthLib.Base.ByteOrder (toLE)

/-- Later coordinate stores preserve an earlier point coordinate when their regions are disjoint. -/
theorem copied_coordinate_preserved (m : Arm64.Memory) (dst src p : BitVec 64)
    (dstValid : (copiedRegion dst 6).Valid) (pValid : (Region.mk p 48).Valid)
    (apart : ∀ q, (Region.mk p 48).Contains q → ¬(copiedRegion dst 6).Contains q) :
    readWords (copyWords m dst src 6) p = readWords m p := by
  apply words_agree _ _ pValid
  intro q within
  exact copied_outside m dst src 6 dstValid q (apart q within)

theorem zero_coordinate_preserved (m : Arm64.Memory) (dst p : BitVec 64)
    (dstValid : (copiedRegion dst 6).Valid) (pValid : (Region.mk p 48).Valid)
    (apart : ∀ q, (Region.mk p 48).Contains q → ¬(copiedRegion dst 6).Contains q) :
    readWords (writeWords m dst (fun _ => 0#64) 6) p = readWords m p := by
  apply words_agree _ _ pValid
  intro q within
  exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ dstValid q (apart q within))

theorem zeroed_coordinate_bytes (m : Arm64.Memory) (dst : BitVec 64) :
    (readWords (writeWords m dst (fun _ => 0#64) 6) dst).bytes = toLE 48 0 := by
  let cleared := writeWords m dst (fun _ => 0#64) 6
  have zero (i : Nat) (fits : i < 6) : cleared.read64 (dst + BitVec.ofNat 64 (8 * i)) = 0 :=
    writeWords_word m dst (fun _ => 0#64) 6 i fits (by decide)
  have h0 : cleared.read64 dst = 0 := by simpa using zero 0 (by decide)
  have h1 : cleared.read64 (dst + 8#64) = 0 := zero 1 (by decide)
  have h2 : cleared.read64 (dst + 16#64) = 0 := zero 2 (by decide)
  have h3 : cleared.read64 (dst + 24#64) = 0 := zero 3 (by decide)
  have h4 : cleared.read64 (dst + 32#64) = 0 := zero 4 (by decide)
  have h5 : cleared.read64 (dst + 40#64) = 0 := zero 5 (by decide)
  change (Crypto.BlsFpNeg.Words.mk (cleared.read64 dst) (cleared.read64 (dst + 8#64))
    (cleared.read64 (dst + 16#64)) (cleared.read64 (dst + 24#64))
    (cleared.read64 (dst + 32#64)) (cleared.read64 (dst + 40#64))).bytes = _
  rw [h0, h1, h2, h3, h4, h5]
  decide +kernel

/-- The three writes used for infinity produce (one, one, zero), with one read from the literal. -/
theorem infinity_stored_values (m : Arm64.Memory) (src x y z : BitVec 64)
    (srcValid : (Region.mk src 48).Valid) (xValid : (Region.mk x 48).Valid)
    (yValid : (Region.mk y 48).Valid) (zValid : (copiedRegion z 6).Valid)
    (xCopyValid : (copiedRegion x 6).Valid) (yCopyValid : (copiedRegion y 6).Valid)
    (sourceAwayX : ∀ p, (Region.mk src 48).Contains p → ¬(copiedRegion x 6).Contains p)
    (xAwayY : ∀ p, (Region.mk x 48).Contains p → ¬(copiedRegion y 6).Contains p)
    (xAwayZ : ∀ p, (Region.mk x 48).Contains p → ¬(copiedRegion z 6).Contains p)
    (yAwayZ : ∀ p, (Region.mk y 48).Contains p → ¬(copiedRegion z 6).Contains p) :
    let m1 := copyWords m x src 6
    let m2 := copyWords m1 y src 6
    let m3 := writeWords m2 z (fun _ => 0#64) 6
    (readWords m3 x).bytes = (readWords m src).bytes ∧
      (readWords m3 y).bytes = (readWords m src).bytes ∧
      (readWords m3 z).bytes = toLE 48 0 := by
  let m1 := copyWords m x src 6
  let m2 := copyWords m1 y src 6
  let m3 := writeWords m2 z (fun _ => 0#64) 6
  have first : readWords m1 x = readWords m src := ARM64.copied_field m x src
  have source : readWords m1 src = readWords m src := copied_coordinate_preserved m x src src xCopyValid srcValid sourceAwayX
  have second : readWords m2 y = readWords m src := (ARM64.copied_field m1 y src).trans source
  have keepX : readWords m2 x = readWords m1 x := copied_coordinate_preserved m1 y src x yCopyValid xValid xAwayY
  have finalX : readWords m3 x = readWords m2 x := zero_coordinate_preserved m2 z x zValid xValid xAwayZ
  have finalY : readWords m3 y = readWords m2 y := zero_coordinate_preserved m2 z y zValid yValid yAwayZ
  exact ⟨congrArg Crypto.BlsFpNeg.Words.bytes (finalX.trans (keepX.trans first)),
    congrArg Crypto.BlsFpNeg.Words.bytes (finalY.trans second), zeroed_coordinate_bytes m2 z⟩

end Crypto.BlsG1Uncompress
