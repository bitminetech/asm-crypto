import Proofs.Ed25519PointEncode.ARM64FieldSeries
import Proofs.Ed25519PointEncode.ARM64ByteWords

namespace Crypto.Ed25519.PointEncode.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.X25519.Add.ARM64 (readWords)
open Crypto.X25519.Add (Words)
open Crypto.Ed25519.FePow.ARM64 (fieldAt field_eq_of_cells)
open Crypto.Ed25519.PublicKey (setSignBit)
open Crypto.BlsFp2SignBit.ARM64.StandardCall (stationary)

def localAddr (s : State) (offset : Nat) : Word := (slice (stackRegion s) offset 32).base

theorem heldField {s t : State} {region : Region} (valid : region.Valid) (extent : region.bytes = 32)
    (cells : ∀ p, region.Contains p → s.mem.cells p = t.mem.cells p) :
    fieldAt s region.base = fieldAt t region.base := by
  apply field_eq_of_cells
  intro i
  have hi : i.val < region.bytes := by rw [extent]; exact i.isLt
  exact cells _ (caller_region_contains_offset region valid i.val hi)

private theorem localField {s t : State} {base : Word} (c : Invocation base) (offset : Nat)
    (fits : offset + 32 ≤ 448)
    (cells : ∀ p, (slice (stackRegion c.cpu) offset 32).Contains p → s.mem.cells p = t.mem.cells p) :
    fieldAt s (localAddr c.cpu offset) = fieldAt t (localAddr c.cpu offset) :=
  heldField (slice_valid c.stackValid fits (by decide)) rfl cells

private theorem inputField {s t : State} {base : Word} (c : Invocation base) (offset : Nat)
    (fits : offset + 32 ≤ 128)
    (cells : ∀ p, (inputRegion c.cpu).Contains p → s.mem.cells p = t.mem.cells p) :
    fieldAt s (slice (inputRegion c.cpu) offset 32).base =
      fieldAt t (slice (inputRegion c.cpu) offset 32).base :=
  heldField (slice_valid c.inputFits fits (by decide)) rfl (fun p h =>
    cells p (slice_inside c.inputFits fits (by decide) p h))

theorem powerValueInLocals {base : Word} (c : Invocation base) (s : State)
    (result : Crypto.Ed25519.FePow.ARM64.ScheduledResult (childPower c) s) :
    fieldAt s (localAddr c.cpu 256) =
      Crypto.Ed25519.FePow.foldedReference (coordinate (pointAt c.cpu) 2) inverseExponent := by
  have output := congrArg Region.base (outputSlice c)
  have actual := result.exact
  change fieldAt s (Crypto.Ed25519.FePow.ARM64.outputArea (powerEntry c.cpu)).base =
    Crypto.Ed25519.FePow.foldedReference
      (fieldAt (powerEntry c.cpu) (Crypto.Ed25519.FePow.ARM64.inputArea (powerEntry c.cpu)).base)
      (Crypto.Ed25519.FePow.ARM64.exponent (powerEntry c.cpu)) at actual
  have input : (Crypto.Ed25519.FePow.ARM64.inputArea (powerEntry c.cpu)).base =
      (slice (inputRegion c.cpu) 64 32).base := (powerEntry_arguments c).z
  have exponent : Crypto.Ed25519.FePow.ARM64.exponent (powerEntry c.cpu) = inverseExponent :=
    by
      change fieldAt (powerEntry c.cpu) (Crypto.Ed25519.FePow.ARM64.exponentArea (powerEntry c.cpu)).base = _
      rw [exponentIdentity c]
      exact exponentKept c
  rw [output, input, exponent] at actual
  have retained := inputField c 64 (by decide) (s := powerEntry c.cpu) (t := c.cpu) fun p h =>
    powerEntry_preserves_outside c p (fun stack => c.stackShared p stack (.inr (.inr (.inr (.inr (.inr h))))))
  rw [retained] at actual
  rw [coordinateAt c.cpu 2]
  exact actual

theorem multiplyValueInLocals {base : Word} {c : Invocation base} {s out : State} (x : Bool)
    (pre : FieldTail c s (multiplyStage x))
    (result : Crypto.Ed25519.FeMul.ARM64.Standard.Result (childMultiply x pre) out) :
    fieldAt out (localAddr c.cpu (freezeSourceOffset x)) =
      Crypto.Ed25519.FeMul.reference
        (fieldAt s (slice (inputRegion c.cpu) (coordinateOffset x) 32).base)
        (fieldAt s (localAddr c.cpu 256)) := by
  have multiply := result.exactBytes
  change fieldAt out (Crypto.Ed25519.FeMul.ARM64.resultAddr ((multiplyStage x).enter s)) =
    Crypto.Ed25519.FeMul.reference
      (fieldAt ((multiplyStage x).enter s) (Crypto.Ed25519.FeMul.ARM64.leftAddr ((multiplyStage x).enter s)))
      (fieldAt ((multiplyStage x).enter s) (Crypto.Ed25519.FeMul.ARM64.rightAddr ((multiplyStage x).enter s)))
    at multiply
  rw [show Crypto.Ed25519.FeMul.ARM64.resultAddr ((multiplyStage x).enter s) = _ from congrArg Region.base (mulResult x pre),
    show Crypto.Ed25519.FeMul.ARM64.leftAddr ((multiplyStage x).enter s) = _ from congrArg Region.base (mulLeft x pre),
    show Crypto.Ed25519.FeMul.ARM64.rightAddr ((multiplyStage x).enter s) = _ from congrArg Region.base (mulRight x pre)]
    at multiply
  have readSame (p : Word) : fieldAt ((multiplyStage x).enter s) p = fieldAt s p := by
    unfold fieldAt
    rw [((multiplyStage x).arguments s).2.2.2.2.2.2.1]
  rw [readSame, readSame] at multiply
  exact multiply

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem freezeValueInLocals {base : Word} {c : Invocation base} {s out : State} (x : Bool)
    (pre : FieldTail c s (freezeStage x))
    (result : Crypto.Ed25519.Freeze.ARM64.Standard.Result (childFreeze x pre) out) :
    fieldAt out (localAddr c.cpu (freezeDestinationOffset x)) =
      Crypto.Ed25519.Freeze.rfcFreeze (fieldAt s (localAddr c.cpu (freezeSourceOffset x))) := by
  have freeze := result.fieldValue
  change EthLib.Base.ByteOrder.ofLE (fieldAt out
    (Crypto.Ed25519.Freeze.ARM64.Standard.resultAddr ((freezeStage x).enter s))) =
    Crypto.Ed25519.Freeze.reference (fieldAt ((freezeStage x).enter s)
      (Crypto.Ed25519.Freeze.ARM64.Standard.inputAddr ((freezeStage x).enter s))) at freeze
  rw [show Crypto.Ed25519.Freeze.ARM64.Standard.resultAddr ((freezeStage x).enter s) = _ from
      congrArg Region.base (freezeCallDestination x pre),
    show Crypto.Ed25519.Freeze.ARM64.Standard.inputAddr ((freezeStage x).enter s) = _ from
      congrArg Region.base (freezeCallSource x pre)] at freeze
  have readSame (p : Word) : fieldAt ((freezeStage x).enter s) p = fieldAt s p := by
    unfold fieldAt
    rw [((freezeStage x).arguments s).2.2.2.2.2.2.1]
  rw [readSame] at freeze
  have equal := freeze.trans (Crypto.Ed25519.Freeze.rfcFreeze_value _).symm
  have bytes := congrArg (EthLib.Base.ByteOrder.toLE 32) equal
  simpa only [EthLib.Base.ByteOrder.toLE_ofLE] using bytes

end Crypto.Ed25519.PointEncode.ARM64
