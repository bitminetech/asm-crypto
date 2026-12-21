import Proofs.KzgVerifyCellKzgProofBatch.InterpolationCopy
import Proofs.KzgVerifyKzgProof.Material

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 3400000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Linear
open Crypto.Kzg.G1Fft (HasPoint pointSlot)
open Crypto.Kzg.TrustedSetupOfBytes (Points Settings reference success_decoded)
open EthLib.Cryptography.Kzg (TrustedSetup)
open Crypto.Baseline (Address)

variable {l : Layout} {v : Input} {a : Values} {m : Arm64.Memory} {i : Nat}

private theorem get_mono {α : Type} {n : Nat} (xs : Vector α n) (f : Fin n → α)
    (eq : xs.toArray = Array.ofFn f) (hi : i < n) : xs[i] = f ⟨i,hi⟩ := by
  have h : i < xs.toArray.size := by simpa using hi
  rw [← Vector.getElem_toArray h]
  simp only [eq,Array.getElem_ofFn]

theorem monomial (p : Points) (hi : i < 4096) :
    p.setup.g1Monomial[i] = p.monomial ⟨i,hi⟩ :=
  get_mono _ _ rfl hi

theorem loaded {st : TrustedSetup} {ptr : Address} (h : Settings ptr m st) (hi : i < 4096) :
    VerifyImpl.Holds m (ptr + BitVec.ofNat 64 (589824 + 144 * i)) st.g1Monomial[i] := by
  obtain ⟨p,rfl,_,g,_⟩ := h
  rw [monomial p hi]
  exact VerifyKzgProof.point_value (g ⟨i,hi⟩)

theorem curve {st : TrustedSetup} (origin : ∃ raw, TrustedSetupOfBytes.reference raw = .ok st) (hi : i < 4096) :
    BlsG1Double.onCurve st.g1Monomial[i] := by
  obtain ⟨raw,h⟩ := origin
  obtain ⟨p,d,rfl⟩ := success_decoded h
  rw [monomial p hi]
  exact BlsG1Decode.uncompress_onCurve (d.monomial _)

theorem interpolantInputs (origin : ∃ raw, TrustedSetupOfBytes.reference raw = .ok v.setup)
    (h : Settings l.settings m v.setup) (stored : Accumulator.Stored l v a.sum m) :
    Data interpolant l v a m := by
  constructor
  · intro i hi
    change i < (v.setup.g1Monomial.toArray.extract 0 64).size at hi
    have small : i < 4096 := by
      rw [Array.size_extract] at hi
      omega
    have eq : (a.terms v interpolant).1[i] = v.setup.g1Monomial[i] := by
      change (v.setup.g1Monomial.toArray.extract 0 64)[i] = _
      simp only [Array.getElem_extract,Nat.zero_add,Vector.getElem_toArray]
      rfl
    rw [eq]
    refine HasPoint.from_value ?_ (curve origin small)
    change VerifyImpl.Holds m (l.settings + BitVec.ofNat 64 589824 + BitVec.ofNat 64 (144 * i)) _
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact loaded h small
  · intro i hi
    exact stored i hi

#print axioms monomial
#print axioms loaded
#print axioms curve
#print axioms interpolantInputs
end Crypto.Kzg.VerifyCellKzgProofBatch.Linear
