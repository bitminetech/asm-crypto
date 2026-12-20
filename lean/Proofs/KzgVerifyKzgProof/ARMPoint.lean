import Proofs.KzgValidateG1.ARMSerial
import Proofs.KzgVerifyKzgProof.Decode
import Proofs.KzgVerifyKzgProof.ARMInvoke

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


open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsFpNeg.ARM64 (readWords)
variable (p : Entry l v base a) (h : Launched l v base fast a s c)

include h in
theorem Launched.point_stack : KzgValidateG1.ARM64.stack s = stackRegion (stack a).child 2736 := by
  unfold KzgValidateG1.ARM64.stack
  rw [h.sp]
  rfl

include h in
theorem Launched.point_input (q : c.point) : BlsG1Uncompress.ARM64.input s = l.source c.source := by
  change (⟨s.readReg64 .x0,48⟩ : Region) = _
  rcases q with rfl | rfl <;> rw [h.actual.1] <;> rfl

include h in
theorem Launched.point_output (q : c.point) :
    KzgValidateG1.ARM64.output s = l.worker.slot c.slot := by
  rw [VerifyImpl.Layout.at_slot]
  change (⟨s.readReg64 .x1,144⟩ : Region) = _
  rcases q with rfl | rfl <;> rw [h.actual.2] <;> rfl

include h p in
theorem Launched.point_bytes (q : c.point) : BlsG1Uncompress.ARM64.inputBytes s = c.encoded v := by
  have old := h.step.trail.data p.inputs p.data.data
  have read := Phase.input_point q old
  rw [← h.point_input q] at read
  exact read

include h p in
theorem Launched.point_room : 2736 ≤ (s.sp).toNat := by
  rw [h.sp]
  exact Nat.le_trans (by change 2736 ≤ 3952;decide) (Stack.available p.inputs.room)

include h p in
theorem Launched.point_away (q : c.point) :
    (KzgValidateG1.ARM64.stack s).Disjoint (KzgValidateG1.ARM64.output s) := by
  rw [h.point_stack,h.point_output q]
  exact p.inputs.child_slot h.step.room (by change 2736 ≤ 3952;decide) c

#print axioms Launched.point_stack
#print axioms Launched.point_input
#print axioms Launched.point_output
#print axioms Launched.point_bytes
#print axioms Launched.point_room
#print axioms Launched.point_away

end Crypto.Kzg.VerifyKzgProof.ARM64.Stages
