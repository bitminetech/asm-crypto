import Proofs.BlsG2Uncompress.Dispatch
import Proofs.BlsG2Uncompress.Zero
import Proofs.BlsG2Uncompress.OutputBytes
import Proofs.BlsG2Double.Representation
import Proofs.BlsG1Uncompress.ARMBytes
import Proofs.BlsFp12Conjugate.Fp6Memory

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3600000
namespace Crypto.BlsG2Uncompress

open Arm64 (Memory)
open Crypto.Baseline (Region)
open Crypto.Poly1305 (Word)
open Crypto.BlsG2Double (pointRegion readPoint)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords words_agree slice slice_valid slice_inside slices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsG1Uncompress.ARM64 (copied_field)
open EthLib.Base.ByteOrder (toLE)

/-- The output copy preserves all six field coefficients, including the two components of Z. -/
theorem copy_point_value (m : Memory) (dst src : Word) :
    readPoint (copyWords m dst src 36) dst = readPoint m src := by
  have a : readWords (copyWords m dst src 36) dst = readWords m src := by
    simpa using copied_coordinates m dst src ⟨0, by decide⟩
  have b : readWords (copyWords m dst src 36) (dst + 48#64) =
      readWords m (src + 48#64) := copied_coordinates m dst src ⟨1, by decide⟩
  have c : readWords (copyWords m dst src 36) (dst + 96#64) =
      readWords m (src + 96#64) := copied_coordinates m dst src ⟨2, by decide⟩
  have d : readWords (copyWords m dst src 36) (dst + 144#64) =
      readWords m (src + 144#64) := copied_coordinates m dst src ⟨3, by decide⟩
  have e : readWords (copyWords m dst src 36) (dst + 192#64) =
      readWords m (src + 192#64) := copied_coordinates m dst src ⟨4, by decide⟩
  have f : readWords (copyWords m dst src 36) (dst + 240#64) =
      readWords m (src + 240#64) := copied_coordinates m dst src ⟨5, by decide⟩
  simp only [readPoint, readFp2, BitVec.add_assoc, show 96#64 + 48#64 = 144#64 by decide,
    show 192#64 + 48#64 = 240#64 by decide, a, b, c, d, e, f]

private theorem before_store (m : Memory) (out : Word) (ok : (pointRegion out).Valid)
    (off start n : Nat) (word : Nat → Word) (earlier : off + 48 ≤ start)
    (fits : start + 8 * n ≤ 288) (pos : 0 < n) :
    readWords (writeWords m (out + BitVec.ofNat 64 start) word n) (out + BitVec.ofNat 64 off) =
      readWords m (out + BitVec.ofNat 64 off) := by
  have fit : start + 8 * n ≤ (pointRegion out).bytes := fits
  have old := slice_valid _ off 48 ok (by omega) (by decide)
  have dst := slice_valid _ start (8*n) ok fit (by omega)
  have disjoint := slices_disjoint _ off 48 start (8*n) ok earlier fit (by decide) (by omega)
  apply words_agree _ _ old
  intro q within
  apply writeWords_outside
  exact caller_outside_delta _ dst q (fun after => disjoint q ⟨within, after⟩)

private theorem keep_literal (m : Memory) (out src : Word)
    (ok : (pointRegion out).Valid) (valid : (Region.mk src 48).Valid)
    (separate : (Region.mk src 48).Disjoint (pointRegion out))
    (start n : Nat) (word : Nat → Word) (fits : start + 8*n ≤ 288) (pos : 0 < n) :
    readWords (writeWords m (out + BitVec.ofNat 64 start) word n) src = readWords m src := by
  have fit : start + 8*n ≤ (pointRegion out).bytes := fits
  have dst := slice_valid _ start (8*n) ok fit (by omega)
  apply words_agree _ _ valid
  intro q within
  apply writeWords_outside
  exact caller_outside_delta _ dst q (fun after =>
    separate q ⟨within, slice_inside _ start (8*n) ok fit (by omega) q after⟩)

def infinityStores (m : Memory) (out src : Word) : Memory :=
  let x := copyWords m out src 6
  let x' := writeWords x (out + 48#64) (fun _ => 0#64) 6
  let y := copyWords x' (out + 96#64) src 6
  writeWords y (out + 144#64) (fun _ => 0#64) 18

theorem infinity_value (m : Memory) (out src : Word)
    (ok : (pointRegion out).Valid) (valid : (Region.mk src 48).Valid)
    (separate : (Region.mk src 48).Disjoint (pointRegion out))
    (literal : (readWords m src).bytes = toLE 48 (2 ^ 384 % BlsFpNeg.modulus)) :
    readPoint (infinityStores m out src) out = infinityPoint := by
  let x := copyWords m out src 6
  let x' := writeWords x (out + 48#64) (fun _ => 0#64) 6
  let y := copyWords x' (out + 96#64) src 6
  let final := writeWords y (out + 144#64) (fun _ => 0#64) 18
  have keepX : readWords x src = readWords m src := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using
      keep_literal m out src ok valid separate 0 6 (fun i => m.read64 (src + BitVec.ofNat 64 (8 * i)))
        (by decide) (by decide)
  have keepX' : readWords x' src = readWords m src :=
    (keep_literal x out src ok valid separate 48 6 (fun _ => 0#64) (by decide) (by decide)).trans keepX
  have k00 : readWords x' out = readWords x out := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using
      before_store x out ok 0 48 6 (fun _ => 0#64) (by decide) (by decide) (by decide)
  have k10 : readWords y out = readWords x' out := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using
      before_store x' out ok 0 96 6 (fun i => x'.read64 (src + BitVec.ofNat 64 (8 * i))) (by decide) (by decide) (by decide)
  have k11 : readWords y (out + 48#64) = readWords x' (out + 48#64) := by
    exact
      before_store x' out ok 48 96 6 (fun i => x'.read64 (src + BitVec.ofNat 64 (8 * i))) (by decide) (by decide) (by decide)
  have k20 : readWords final out = readWords y out := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using
      before_store y out ok 0 144 18 (fun _ => 0#64) (by decide) (by decide) (by decide)
  have k21 : readWords final (out + 48#64) = readWords y (out + 48#64) := by
    exact
      before_store y out ok 48 144 18 (fun _ => 0#64) (by decide) (by decide) (by decide)
  have k22 : readWords final (out + 96#64) = readWords y (out + 96#64) := by
    exact
      before_store y out ok 96 144 18 (fun _ => 0#64) (by decide) (by decide) (by decide)
  have h0 := (k20.trans (k10.trans k00)).trans (copied_field m out src)
  have h1 : (readWords x' (out + 48#64)).bytes = toLE 48 0 := by
    simpa using zero_field .infinityX x (out + 48#64) 0 (by decide)
  have h2 := k22.trans ((copied_field x' (out + 96#64) src).trans keepX')
  have h3 : (readWords final (out + 144#64)).bytes = toLE 48 0 := by
    simpa [BitVec.add_assoc] using zero_field .infinityYZ y (out + 144#64) 0 (by decide)
  have h4 : (readWords final (out + 192#64)).bytes = toLE 48 0 := by
    simpa [BitVec.add_assoc] using zero_field .infinityYZ y (out + 144#64) 6 (by decide)
  have h5 : (readWords final (out + 240#64)).bytes = toLE 48 0 := by
    simpa [BitVec.add_assoc] using zero_field .infinityYZ y (out + 144#64) 12 (by decide)
  change readPoint final out = _
  simp only [readPoint, readFp2, BlsFp2Add.Coefficients.bytes, BitVec.add_assoc,
    show 96#64 + 48#64 = 144#64 by decide, show 192#64 + 48#64 = 240#64 by decide,
    h0, k21, k11, h1, h2, h3, h4, h5, literal]
  rfl

#print axioms copy_point_value
#print axioms infinity_value

end Crypto.BlsG2Uncompress
