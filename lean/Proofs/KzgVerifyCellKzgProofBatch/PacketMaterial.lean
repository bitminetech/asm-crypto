import Proofs.KzgVerifyCellKzgProofBatch.Packet
import Proofs.KzgVerifyCellKzgProofBatch.LinearInterpolant
import Proofs.KzgVerifyBlobKzgProofBatch.PacketNeg
import Proofs.BlsG2Uncompress.PointMemory

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 3400000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Assembly

open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages.Workspace (slot Ready Usable)
open Crypto.Kzg.G1Fft (HasPoint same_point)
open Crypto.Kzg.TrustedSetupOfBytes (Points Settings success_decoded)
open EthLib.Cryptography.Kzg (TrustedSetup)
open EthLib.Cryptography.Bls (G1)
open Crypto.BlsFp12Conjugate (copyWords copied_outside)
open Crypto.BlsPairingCheck (read_stored outside_store)
open Crypto.Kzg.VerifyImpl (Holds)
open Crypto.BlsG1Double (readPoint pointValue point_value)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Differences (held read_setup neg_coordinates)
variable {l : Layout} {v : Input} {a : Values} {m t : Arm64.Memory} {i : Nat}
  {r : Region} {n cap x len : Nat}

private theorem get_mono {α : Type} {n : Nat} (xs : Vector α n) (f : Fin n → α)
    (eq : xs.toArray = Array.ofFn f) (hi : i < n) : xs[i] = f ⟨i,hi⟩ := by
  have h : i < xs.toArray.size := by simpa using hi
  rw [← Vector.getElem_toArray h]
  simp only [eq,Array.getElem_ofFn]

theorem monomial (p : Points) (hi : i < 65) :
    p.setup.g2Monomial[i] = p.second ⟨i,hi⟩ :=
  get_mono _ _ rfl hi

theorem loaded {st : TrustedSetup} {ptr : Address} (h : Settings ptr m st) (hi : i < 65) :
    BlsG2Mul.Holds m (ptr + BitVec.ofNat 64 (1179648 + 288 * i)) st.g2Monomial[i] := by
  obtain ⟨p,rfl,_,_,g⟩ := h
  rw [monomial p hi]
  exact VerifyKzgProof.setup_value (g ⟨i,hi⟩)

theorem curve {st : TrustedSetup} (origin : ∃ raw, TrustedSetupOfBytes.reference raw = .ok st) (hi : i < 65) :
    BlsG2Double.onCurve st.g2Monomial[i] := by
  obtain ⟨raw,h⟩ := origin
  obtain ⟨p,d,rfl⟩ := success_decoded h
  rw [monomial p hi]
  exact BlsG2Uncompress.uncompress_onCurve (d.second _)


theorem valid (h : Settings l.settings m v.setup) :
    BlsG2Neg.Valid (BlsG2Neg.pointAt m (l.settings + 1179648#64)) := by
  rw [read_setup]
  exact BlsHashToG2.canonical_point (loaded h (i := 0) (by decide)).canonical

theorem negative {p : Address} (h : Settings l.settings m v.setup)
    (out : BlsG2Neg.EthLibResult (BlsG2Neg.pointAt m (l.settings + 1179648#64))
      (BlsG2Neg.pointAt t p)) :
    BlsG2Mul.Holds t p (G1.neg v.setup.g2Monomial[0]) := by
  rw [read_setup,read_setup] at out
  unfold BlsG2Mul.Holds
  rw [BlsG2Double.point_value]
  exact (neg_coordinates out).trans (congrArg (fun q => BlsG2Double.coordinates (G1.neg q))
    (loaded h (i := 0) (by decide)).decode_eq)

#print axioms monomial
#print axioms loaded
#print axioms curve
#print axioms valid
#print axioms negative
end Crypto.Kzg.VerifyCellKzgProofBatch.Assembly
