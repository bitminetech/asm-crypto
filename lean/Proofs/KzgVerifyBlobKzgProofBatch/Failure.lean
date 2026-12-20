import Proofs.KzgVerifyBlobKzgProofBatch.Validation
import Reference.KzgValidateG1
import Proofs.KzgBlobToPoly.ReferencePrefix

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch

open EthLib.Cryptography.Kzg (KzgError Bytes48 Blob validateKzgG1Point blobToPolynomial
  Polynomial evaluatePolynomialInEvaluationForm computeChallenge)
open EthLib.Cryptography.Bls (Fr)

inductive Check where
  | commitment | parse | proof
  deriving DecidableEq

def Check.code : Check → BitVec 64
  | .commitment => 13
  | .parse => 10
  | .proof => 14

def Check.raw : Check → BitVec 64
  | .parse => 10
  | _ => 5

theorem Check.nonzero (k : Check) : k.raw ≠ 0 ∧ k.code ≠ 0 := by cases k <;> decide

structure FailureSite where
  pc : Nat
  fail : Nat

def FailureSite.delta (s : FailureSite) := BitVec.ofNat 64 (s.fail - s.pc)

def armFailure : Check → FailureSite
  | .commitment => ⟨248,1536⟩
  | .parse => ⟨268,1432⟩
  | .proof => ⟨368,1572⟩

def rvFailure : Check → FailureSite
  | .commitment => ⟨194,1340⟩
  | .parse => ⟨218,1246⟩
  | .proof => ⟨324,1372⟩

def x86Failure : Check → FailureSite
  | .commitment => ⟨243,2328⟩
  | .parse => ⟨279,2273⟩
  | .proof => ⟨418,2348⟩

variable {v : Input} {i : Nat} {a : Batch} {k : Check} {b : Blob} {cb pb : Bytes48}

inductive Rejected (b : Blob) (cb pb : Bytes48) : Check → Prop where
  | commitment {e} (bad : validateKzgG1Point cb = .error e) : Rejected b cb pb .commitment
  | parse {c j} (hc : validateKzgG1Point cb = .ok c)
      (bad : blobToPolynomial b = .error (.invalidFieldElement j)) : Rejected b cb pb .parse
  | proof {c poly z y e} (hc : validateKzgG1Point cb = .ok c)
      (parsed : blobToPolynomial b = .ok poly) (hz : computeChallenge b ⟨cb⟩ = z)
      (hy : evaluatePolynomialInEvaluationForm poly z = .ok y)
      (bad : validateKzgG1Point pb = .error e) : Rejected b cb pb .proof

def fields (blob : Blob) :=
  List.ofFn (n := 4096) fun i => EthLib.Cryptography.Kzg.fieldElementBytes (k := 4096) blob i

theorem parse_failed {j} (h : blobToPolynomial b = .error (.invalidFieldElement j)) :
    BlobToPoly.status (fields b) = 10 := by
  have e : (blobToPolynomial b).map (·.map FrInverse.encode) =
      (BlobToPoly.prefixOutcome 0 (fields b)).map List.toArray :=
    BlobToPoly.reference_outcome (count := 4096) b
  rw [h,BlobToPoly.prefixOutcome] at e
  unfold BlobToPoly.status
  split
  · rename_i full
    rw [if_pos full] at e
    cases e
  · rfl

theorem Rejected.status (bad : Rejected b cb pb k) :
    (match k with
    | .commitment => Crypto.KzgValidateG1.status cb
    | .parse => BlobToPoly.status (fields b)
    | .proof => Crypto.KzgValidateG1.status pb) = k.raw := by
  cases bad with
  | commitment h => simp [Crypto.KzgValidateG1.status,Crypto.KzgValidateG1.reference,h,Except.toOption,Check.raw]
  | parse _ h => exact parse_failed h
  | proof _ _ _ _ h => simp [Crypto.KzgValidateG1.status,Crypto.KzgValidateG1.reference,h,Except.toOption,Check.raw]

structure Failed (v : Input) (i : Nat) (a : Batch) (k : Check) : Prop extends Prefix v i a where
  lt : i < v.blobs.size
  bad : Rejected (v.blobs[i]) (v.commitments[i]'(lt.trans_eq commitments.symm))
    (v.proofs[i]'(lt.trans_eq proofs.symm)) k

theorem Failed.answer (h : Failed v i a k) : reference v = (k.code,none) := by
  obtain ⟨h,lt,bad⟩ := h
  cases bad with
  | commitment fail => exact h.reject lt (bad_commitment fail)
  | parse hc fail => exact h.reject lt (bad_blob hc fail)
  | proof hc parsed hz hy fail => exact h.reject lt (bad_proof hc parsed hz hy fail)

#print axioms Check.nonzero
#print axioms Rejected.status
#print axioms Failed.answer
end Crypto.Kzg.VerifyBlobKzgProofBatch
