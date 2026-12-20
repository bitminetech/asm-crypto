import Proofs.KzgVerifyBlobKzgProof.Answer

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyBlobKzgProof

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Within Unchanged flip)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsCoreVerifyPoint (Child)
open Crypto.HMACSHA256 (stackRegion disjoint_subsets)
open Crypto.Kzg.VerifyImpl (Slot)
open EthLib.Cryptography.Bls (Fp G1 G2 Fr)
open EthLib.Cryptography.Kzg (validateKzgG1Point bytesToBlsField)
variable {l : Layout} {v : Input} {k child : Stack} {m n u : Arm64.Memory}
  {a : Slot} {d : Nat} {c p : G1 Fp} {z y : Fr} {r : Address}

open Crypto.BlsFpNeg (FieldElement)
open Crypto.Kzg.VerifyKzgProof (point_value)

inductive Phase where
  | commitment | parse | proof | verify
  deriving DecidableEq

def Phase.slot : Phase → Slot
  | .commitment => .commitment
  | .parse => .work
  | .proof => .proof
  | .verify => .work

def Phase.source : Phase → Source
  | .commitment => .commitment
  | .parse => .blob
  | .proof => .proof
  | .verify => .settings

def Phase.next : Phase → Phase
  | .commitment => .parse
  | .parse => .proof
  | .proof | .verify => .verify

def Phase.failure : Phase → Address
  | .commitment => 13
  | .parse => 10
  | .proof => 14
  | .verify => 0

def Phase.status : Phase → Input → Address
  | .commitment,v => KzgValidateG1.status v.commitment
  | .proof,v => KzgValidateG1.status v.proof
  | .parse,v => if (EthLib.Cryptography.Kzg.blobToPolynomial v.blob).isOk then 0 else 10
  | .verify,_ => 0

def PointResult (bytes : FieldElement) (base : Address) (m : Arm64.Memory) (r : Address) :=
  r = KzgValidateG1.status bytes ∧
    ∀ point, KzgValidateG1.reference bytes = some point → BlsG1Double.readPoint m base = point

def Parsed (l : Layout) (v : Input) (m : Arm64.Memory) (r : Address) : Phase → Prop
  | .commitment => PointResult v.commitment l.worker.area m r
  | .proof => PointResult v.proof l.worker.proof m r
  | .parse | .verify => False

theorem Parsed.status {i} (h : Parsed l v m r i) : r = i.status v := by
  cases i with
  | parse | verify => exact False.elim h
  | _ => exact h.1

theorem PointResult.outcome {b : FieldElement} {addr : Address} (h : PointResult b addr m r) :
    (∃ q, validateKzgG1Point b = .ok q ∧ r = 0 ∧ VerifyImpl.Holds m addr q) ∨
    (∃ e, validateKzgG1Point b = .error e ∧ r = 5) := by
  obtain ⟨eq,val⟩ := h
  unfold KzgValidateG1.status KzgValidateG1.reference at eq
  unfold KzgValidateG1.reference at val
  cases g : validateKzgG1Point b with
  | error e => rw [g] at eq; exact .inr ⟨e,rfl,eq⟩
  | ok q =>
    rw [g] at eq val
    exact .inl ⟨q,rfl,eq,point_value (val _ rfl)⟩

#print axioms Parsed.status
#print axioms PointResult.outcome

end Crypto.Kzg.VerifyBlobKzgProof
