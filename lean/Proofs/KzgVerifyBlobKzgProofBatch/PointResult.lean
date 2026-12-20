import Proofs.KzgVerifyBlobKzgProofBatch.PointRow
import Proofs.KzgVerifyBlobKzgProofBatch.Failure
import Proofs.KzgVerifyBlobKzgProof.Step
import Proofs.KzgG1Fft.Results

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1400000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.PointRow
open EthLib.Cryptography.Kzg (Bytes48 validateKzgG1Point)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Kzg.G1Fft (HasPoint)
open Crypto.Kzg.VerifyBlobKzgProof (PointResult)
open Crypto.Kzg.VerifyKzgProof (point_curve)

def check (r : PointRow) : Check := if r.proof then .proof else .commitment

def read (r : PointRow) (m : Arm64.Memory) : Bytes48 := (readWords m r.source.base).bytes

variable {v : Input} {r : PointRow} {a : Batch} {m : Arm64.Memory} {code : BitVec 64}

def encoded (f : Failed v r.index a r.check) :=
  if r.proof then v.proofs[r.index]'(f.lt.trans_eq f.proofs.symm)
  else v.commitments[r.index]'(f.lt.trans_eq f.commitments.symm)

theorem failure (f : Failed v r.index a r.check)
    (result : PointResult (encoded f) r.output.base m code) :
    code = r.check.raw ∧ reference v = (r.check.code,none) := by
  refine ⟨result.1.trans ?_,f.answer⟩
  rcases r with ⟨proof,src,dst,cap,n,i⟩
  cases proof <;> exact f.bad.status

theorem success {b : Bytes48} {p : Point} (ok : validateKzgG1Point b = .ok p)
    (result : PointResult b r.output.base m code) :
    code = 0 ∧ HasPoint m r.output p := by
  rcases result.outcome with ⟨q,h,zero,holds⟩ | ⟨e,h,_⟩
  · rw [ok] at h
    cases h
    exact ⟨zero,HasPoint.from_value holds (point_curve ok)⟩
  · rw [ok] at h
    cases h

#print axioms failure
#print axioms success
end Crypto.Kzg.VerifyBlobKzgProofBatch.PointRow
