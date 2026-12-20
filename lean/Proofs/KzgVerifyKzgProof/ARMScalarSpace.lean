import Proofs.KzgBlobToPoly.ARMParserEffect
import Proofs.KzgVerifyKzgProof.ARMPoint

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyKzgProof.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {v : Input} {l : Layout} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.KzgVerifyKzgProof.Image

variable {b : State}

open Crypto.BlsHashToG2Point.ARM64 (returned)
variable {fast : Bool}

variable {c : Phase}

open Wrapper (callPC returnPC delta entered)


open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.HMACSHA256 (stackRegion)
variable (p : Entry l v base a) (h : Launched l v base fast a s c)

include h in
theorem Launched.scalar_stack : Crypto.Kzg.FrFromBytes.ARM64.stackRegion s = stackRegion (stack a).child 128 := by
  change (⟨s.sp - 128#64,128⟩ : Region) = _
  rw [h.sp]
  rfl

include h in
theorem Launched.scalar_input (q : c.scalar) : Crypto.Kzg.FrFromBytes.ARM64.inputRegion s = l.source c.source := by
  change (⟨s.readReg64 .x0,32⟩ : Region) = _
  rcases q with rfl | rfl <;> rw [h.actual.1] <;> rfl

include h in
theorem Launched.scalar_output (q : c.scalar) :
    Crypto.Kzg.FrFromBytes.ARM64.outputRegion s = l.worker.slot c.slot := by
  rw [VerifyImpl.Layout.at_slot]
  change (⟨s.readReg64 .x1,32⟩ : Region) = _
  rcases q with rfl | rfl <;> rw [h.actual.2] <;> rfl

include h p in
theorem Launched.scalar_bytes (q : c.scalar) :
    digestAt (memory s) (s.readReg64 .x0) = c.fieldBytes v := by
  have old := h.step.trail.data p.inputs p.data.data
  rcases q with rfl | rfl
  · rw [h.actual.1];exact old.z
  · rw [h.actual.1];exact old.y

include h p in
theorem Launched.scalar_bounds : (Crypto.Kzg.FrFromBytes.ARM64.stackRegion s).Valid ∧ Within (Crypto.Kzg.FrFromBytes.ARM64.stackRegion s) (stack a).full := by
  have fit : 128 ≤ (stack a).depth := by change 128 ≤ 3952;decide
  rw [h.scalar_stack]
  exact ⟨Stack.child_valid p.inputs.room fit,Stack.child_in p.inputs.room fit⟩

include h p in
theorem Launched.scalar_separated (q : c.scalar) :
    (Crypto.Kzg.FrFromBytes.ARM64.stackRegion s).Disjoint (Crypto.Kzg.FrFromBytes.ARM64.inputRegion s) ∧
    (Crypto.Kzg.FrFromBytes.ARM64.outputRegion s).Disjoint (Crypto.Kzg.FrFromBytes.ARM64.inputRegion s) ∧
    (Crypto.Kzg.FrFromBytes.ARM64.stackRegion s).Disjoint (Crypto.Kzg.FrFromBytes.ARM64.outputRegion s) := by
  rw [h.scalar_input q,h.scalar_output q]
  have worker := p.inputs.outer h.step.room
  have inside := (h.scalar_bounds p).2
  exact ⟨fun x hit => p.inputs.inputs c.source x ⟨inside x hit.1,hit.2⟩,
    fun x hit => p.inputs.valid.stable c.source x ⟨hit.2,p.inputs.valid.area_in h.step.room x
      ((p.inputs.valid.worker h.step.room).inside c.slot x hit.1)⟩,
    fun x hit => worker.saved c.slot x ⟨inside x hit.1,hit.2⟩⟩

#print axioms Launched.scalar_stack
#print axioms Launched.scalar_input
#print axioms Launched.scalar_output
#print axioms Launched.scalar_bytes
#print axioms Launched.scalar_bounds
#print axioms Launched.scalar_separated

end Crypto.Kzg.VerifyKzgProof.ARM64.Stages
