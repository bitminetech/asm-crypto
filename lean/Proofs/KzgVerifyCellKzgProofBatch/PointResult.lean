import Proofs.KzgVerifyCellKzgProofBatch.PointRow
import Proofs.KzgVerifyCellKzgProofBatch.Outcome
import Proofs.KzgVerifyBlobKzgProof.Step
import Proofs.KzgG1Fft.Results

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1400000

namespace Crypto.Kzg.VerifyCellKzgProofBatch.PointRow
open EthLib.Cryptography.Kzg (Bytes48 validateKzgG1Point)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Kzg.G1Fft (HasPoint)
open Crypto.Kzg.VerifyBlobKzgProof (PointResult)
open Crypto.Kzg.VerifyKzgProof (point_curve)

open VerifyBlobKzgProofBatch (Point)

def read (r : PointRow) (m : Arm64.Memory) : Bytes48 := (readWords m r.source.base).bytes

variable {v : Input} {r : PointRow} {l : Layout} {m : Arm64.Memory} {code : BitVec 64}

theorem input_bytes (h : l.Contents v m) (ok : Ready v) (proof : Bool) {k : Nat}
    (lt : k < v.commitments.size) (d : Nat) :
    (make l v proof k d).read m =
      if proof then v.proofs[k]'(lt.trans_eq ok.proofs.symm) else v.commitments[k] := by
  cases proof
  · exact h.key k lt
  · exact h.proof k (lt.trans_eq ok.proofs.symm)

theorem failure {b : Bytes48} {e : EthLib.Cryptography.Kzg.KzgError}
    (err : validateKzgG1Point b = .error e)
    (result : PointResult b r.output.base m code) : code = 5 := by
  rcases result.outcome with ⟨_,ok,_⟩ | ⟨_,_,bad⟩
  · rw [err] at ok
    cases ok
  · exact bad

theorem success {b : Bytes48} {p : Point} (ok : validateKzgG1Point b = .ok p)
    (result : PointResult b r.output.base m code) :
    code = 0 ∧ HasPoint m r.output p := by
  rcases result.outcome with ⟨q,h,zero,holds⟩ | ⟨e,h,_⟩
  · rw [ok] at h
    cases h
    exact ⟨zero,HasPoint.from_value holds (point_curve ok)⟩
  · rw [ok] at h
    cases h

#print axioms input_bytes
#print axioms failure
#print axioms success
end Crypto.Kzg.VerifyCellKzgProofBatch.PointRow
