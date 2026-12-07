import Proofs.BlsG2Compress.ARMToBytes
import Proofs.BlsG2Compress.ARMPrefix

namespace Crypto.BlsG2Compress.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsFp6Neg (readFp2 fp2_bytes_agree)
open Crypto.BlsFpNeg.ARM64 (readWords)

theorem AfterBytes.outside_parent {base : Address} (c : Invocation base) {i : Coefficient}
    {before out : State} (step : AfterBytes i base c.cpu before out)
    (p : Address) (outside : ¬(scope base c.cpu).exclusive p) :
    out.mem.cells p = before.mem.cells p :=
  step.unchanged p
    (fun h => outside (.inr (regionSlice_inside _ _ _ (frame_valid c) (by change 1232 + 320 ≤ 1856; decide) p h)))
    (fun h => outside (.inl (i.destination_inside c p h)))

theorem AfterBytes.context {base : Address} (c : Invocation base) {i : Coefficient}
    {before out : State} {events} (step : AfterBytes i base c.cpu before out)
    (prior : Context base c.cpu before) (path : LinkedExecution (imageAt base) before events out) :
    Context base c.cpu out := by
  apply prior.advance path
  · intro p held
    apply step.outside_parent c p
    intro touched
    exact touched.elim (fun h => c.apart p ⟨held, h⟩) (fun h => c.stackInput p ⟨held, h⟩)
  · intro p held
    exact step.outside_parent c p (fun h => c.noConstantWrite p h held)

theorem keeps_affine {base : Address} (c : Invocation base) {i : Coefficient} {s t : State}
    (step : AfterBytes i base c.cpu s t) (j : Coefficient) :
    readWords t.mem (j.source c.cpu).base = readWords s.mem (j.source c.cpu).base := by
  apply Crypto.BlsFp2Mul.read_field_agree _ (j.source_valid c)
  intro p held
  exact step.unchanged p (fun h => j.work_source c p ⟨h, held⟩)
    (fun h => c.stackOutput p ⟨i.destination_inside c p h, j.source_inside c p held⟩)

theorem keeps_y {base : Address} (c : Invocation base) {i : Coefficient} {s t : State}
    (step : AfterBytes i base c.cpu s t) :
    readFp2 t.mem (affineY c.cpu).base = readFp2 s.mem (affineY c.cpu).base := by
  have valid : (affineY c.cpu).Valid :=
    regionSlice_valid _ _ _ (frame_valid c) (by change 1648 + 96 ≤ 1856; decide)
  apply fp2_bytes_agree _ _ valid
  intro p held
  have inside : (frame c.cpu).Contains p :=
    regionSlice_inside _ _ _ (frame_valid c) (by decide : 1648 + 96 ≤ 1856) p held
  have separate : (bytesWork c.cpu).Disjoint (affineY c.cpu) :=
    regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by decide : 1232 + 320 ≤ 1648)
      (by decide : 1648 + 96 ≤ 1856)
  exact step.unchanged p (fun h => separate p ⟨h, held⟩)
    (fun h => c.stackOutput p ⟨i.destination_inside c p h, inside⟩)

theorem low_keeps_high {base : Address} (c : Invocation base) {s t : State}
    (step : AfterBytes .low base c.cpu s t) :
    readWords t.mem (Coefficient.high.destination c.cpu).base =
      readWords s.mem (Coefficient.high.destination c.cpu).base := by
  apply Crypto.BlsFp2Mul.read_field_agree _ (Coefficient.high.destination_valid c)
  intro p held
  have separate : (Coefficient.high.destination c.cpu).Disjoint (Coefficient.low.destination c.cpu) :=
    regionSlices_disjoint _ _ _ _ _ c.validOutput (by decide : 0 + 48 ≤ 48)
      (by decide : 48 + 48 ≤ 96)
  exact step.unchanged p
    (fun h => c.stackOutput p ⟨Coefficient.high.destination_inside c p held,
      regionSlice_inside _ _ _ (frame_valid c) (by decide : 1232 + 320 ≤ 1856) p h⟩)
    (fun h => separate p ⟨held, h⟩)

theorem affine_encodings {base : Address} {origin before out : State}
    (state : AfterAffine base origin before out) :
    let x := readFp2 out.mem (affineArea origin).base
    let y := readFp2 out.mem (affineY origin).base
    Crypto.BlsG2Neg.ValidCoordinate x.bytes ∧ Crypto.BlsG2Neg.ValidCoordinate y.bytes ∧
      Crypto.BlsFpToBytes.reference x.c1.bytes = Coefficient.high.encoding origin ∧
      Crypto.BlsFpToBytes.reference x.c0.bytes = Coefficient.low.encoding origin ∧
      Crypto.BlsFp2SignBit.reference y.c0.bytes y.c1.bytes =
        BitVec.ofNat 64 (EthLib.Cryptography.Bls.Fp2.signBit
          (Crypto.BlsG2Affine.decode (point origin)).toAffine.2).toNat := by
  apply affine_components
  simpa only [Crypto.BlsFp6MulV.representative, Crypto.BlsFp2Add.Coefficients.bytes,
    Crypto.BlsFp2Add.Coefficients.values, Crypto.BlsFpNeg.ofLE_words] using state.pointValue

end Crypto.BlsG2Compress.ARM64
