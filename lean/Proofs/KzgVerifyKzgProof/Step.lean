import Proofs.KzgVerifyKzgProof.Answer

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyKzgProof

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
open Crypto.Kzg.FrSub (ScalarBytes)

inductive Phase where
  | commitment | z | y | proof | verify
  deriving DecidableEq

def Phase.slot : Phase → Slot
  | .commitment => .commitment
  | .z => .z
  | .y => .y
  | .proof => .proof
  | .verify => .work

def Phase.source : Phase → Source
  | .commitment => .commitment
  | .z => .z
  | .y => .y
  | .proof => .proof
  | .verify => .settings

def Phase.next : Phase → Phase
  | .commitment => .z
  | .z => .y
  | .y => .proof
  | .proof | .verify => .verify

def Phase.failure : Phase → Address
  | .commitment => 13
  | .z | .y => 10
  | .proof => 14
  | .verify => 0

def Phase.status : Phase → Input → Address
  | .commitment,v => KzgValidateG1.status v.commitment
  | .proof,v => KzgValidateG1.status v.proof
  | .z,v => FrFromBytes.status v.z
  | .y,v => FrFromBytes.status v.y
  | .verify,_ => 0

def PointResult (bytes : FieldElement) (base : Address) (m : Arm64.Memory) (r : Address) :=
  r = KzgValidateG1.status bytes ∧
    ∀ point, KzgValidateG1.reference bytes = some point → BlsG1Double.readPoint m base = point

def ScalarResult (bytes : ScalarBytes) (base : Address) (m : Arm64.Memory) (r : Address) :=
  r = FrFromBytes.status bytes ∧ ∀ value, FrFromBytes.parse bytes = some value →
    VerifyImpl.field m base = value

def Parsed (l : Layout) (v : Input) (m : Arm64.Memory) (r : Address) : Phase → Prop
  | .commitment => PointResult v.commitment l.worker.area m r
  | .proof => PointResult v.proof l.worker.proof m r
  | .z => ScalarResult v.z l.worker.z m r
  | .y => ScalarResult v.y l.worker.y m r
  | .verify => False

theorem Parsed.status {i} (h : Parsed l v m r i) : r = i.status v := by
  cases i with
  | verify => exact False.elim h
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

theorem ScalarResult.outcome {b : ScalarBytes} {addr : Address} (h : ScalarResult b addr m r) :
    (∃ x, bytesToBlsField b = .ok x ∧ r = 0 ∧ VerifyImpl.ScalarAt m addr x) ∨
    (bytesToBlsField b = .error (.invalidFieldElement none) ∧ r = 10) := by
  have pr : FrFromBytes.PinnedResult b r (VerifyImpl.field m addr) True := by
    apply FrFromBytes.pinned_result _ _ _ _ h.1
    cases e : FrFromBytes.parse b with
    | some x => exact h.2 x e
    | none => trivial
  exact (field_outcome pr).imp_right (fun f => ⟨f.1,f.2.1⟩)

#print axioms Parsed.status
#print axioms PointResult.outcome
#print axioms ScalarResult.outcome

end Crypto.Kzg.VerifyKzgProof
