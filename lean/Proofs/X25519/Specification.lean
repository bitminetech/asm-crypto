import Proofs.X25519.ZeroResult
import Reference.X25519EthLib

namespace Crypto.X25519.Ladder

open Crypto.X25519.Add (FieldElement Words)
open Crypto.Ed25519.Freeze (reduceWords)
open EthLib.Base.ByteOrder (ofLE)
attribute [local irreducible] Pinned.ethLibReference

inductive Status where
  | ok
  | zero
  deriving DecidableEq

def Status.code : Status → Nat
  | .ok => 0
  | .zero => 7

def referenceStatus (scalar u : FieldElement) : Status :=
  match Pinned.ethLibReference scalar u with
  | some _ => .ok
  | none => .zero

theorem referenceStatus_zero_iff (scalar u : FieldElement) :
    referenceStatus scalar u = .zero ↔ sharedCoordinate scalar u = 0 := by
  unfold referenceStatus
  rw [← Pinned.reference_eq_ethLib]
  unfold reference
  split <;> simp_all

/-- Each native boundary supplies the public addresses and linkage, including
its stack and return location, and compares runs under a common profile. -/
structure PublicBoundary (Profile : Type) where
  scalarAddress : BitVec 64
  coordinateAddress : BitVec 64
  resultAddress : BitVec 64
  stackPointer : BitVec 64
  codeBase : BitVec 64
  returnAddress : BitVec 64
  profile : Profile

/-- The disclosed return status is computed from the independent reference.
Architectural results and secret input/output bytes are outside this relation. -/
def SamePublic {Profile : Type} (left right : PublicBoundary Profile)
    (scalarLeft coordinateLeft scalarRight coordinateRight : FieldElement) : Prop :=
  left = right ∧ referenceStatus scalarLeft coordinateLeft =
    referenceStatus scalarRight coordinateRight

theorem SamePublic.zero_iff {Profile : Type} {left right : PublicBoundary Profile}
    {scalarLeft coordinateLeft scalarRight coordinateRight : FieldElement}
    (same : SamePublic left right scalarLeft coordinateLeft scalarRight coordinateRight) :
    (sharedCoordinate scalarLeft coordinateLeft = 0 ↔
      sharedCoordinate scalarRight coordinateRight = 0) := by
  rw [← referenceStatus_zero_iff, ← referenceStatus_zero_iff, same.2]

def referenceResult (scalar u before : FieldElement) : Status × FieldElement :=
  match Pinned.ethLibReference scalar u with
  | some output => (.ok, output)
  | none => (.zero, before)

theorem failure_preserves_result {scalar u before : FieldElement}
    (zero : referenceStatus scalar u = .zero) :
    referenceResult scalar u before = (.zero, before) := by
  have coordinate := (referenceStatus_zero_iff scalar u).mp zero
  rw [referenceResult, ← Pinned.reference_eq_ethLib, reference, if_pos coordinate]

theorem referenceResult_status (scalar u before : FieldElement) :
    (referenceResult scalar u before).1 = referenceStatus scalar u := by
  unfold referenceResult referenceStatus
  cases Pinned.ethLibReference scalar u <;> rfl

/-- Native reduction and the zero check select the appropriate branch of the
same contract. This theorem applies to every admitted 32-byte input pair. -/
theorem outcome_refines {scalar u before : FieldElement} {w : Words}
    (coordinate : canonicalCoordinate (ofLE w.bytes) = sharedCoordinate scalar u) :
    (if zeroProbe (reduceWords w) = 0#64 then (Status.zero, before)
      else (Status.ok, (reduceWords w).bytes)) = referenceResult scalar u before := by
  have refined := reference_of_result (w := w) coordinate
  have mapped := congrArg (fun result : Option FieldElement =>
    match result with
    | some bytes => (Status.ok, bytes)
    | none => (Status.zero, before)) refined
  rw [referenceResult, ← Pinned.reference_eq_ethLib]
  by_cases zero : zeroProbe (reduceWords w) = 0#64 <;>
    simpa only [zero, if_true, if_false] using mapped

theorem matching_branch_of_status {scalarLeft coordinateLeft scalarRight coordinateRight : FieldElement}
    {left right : Words}
    (leftValue : canonicalCoordinate (ofLE left.bytes) = sharedCoordinate scalarLeft coordinateLeft)
    (rightValue : canonicalCoordinate (ofLE right.bytes) = sharedCoordinate scalarRight coordinateRight)
    (disclosed : referenceStatus scalarLeft coordinateLeft = referenceStatus scalarRight coordinateRight) :
    (zeroProbe (reduceWords left) = 0#64 ↔ zeroProbe (reduceWords right) = 0#64) := by
  have leftFit := EthLib.Base.ByteOrder.ofLE_lt left.bytes
  have rightFit := EthLib.Base.ByteOrder.ofLE_lt right.bytes
  rw [reduced_probe_is_zero, reduced_probe_is_zero, ← canonical_correct _ leftFit,
    ← canonical_correct _ rightFit, leftValue, rightValue,
    ← referenceStatus_zero_iff, ← referenceStatus_zero_iff, disclosed]

end Crypto.X25519.Ladder
