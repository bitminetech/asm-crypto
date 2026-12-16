import Proofs.BlsG2MulNegX.ARMCalls
import Proofs.BlsG2Mul.ARMLinked
import Proofs.BlsG2Neg.ARM64Linked

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG2MulNegX.ARM64
open Crypto.ARM64.Imported Crypto.BlsG2MulNegXImage
open Crypto.X25519.Add (Word)
open Crypto.Poly1305.ARM64 (Replay localInstruction)

inductive Image where
  | wrapper
  | mul (routine : BlsG2Mul.ARM64.Image)
  | neg (routine : BlsG2Neg.ARM64.Image)

def mulBase (base : Word) : Word := base + BitVec.ofInt 64 arm64MulDelta
def negBase (base : Word) : Word := base + BitVec.ofInt 64 arm64NegDelta

def Image.program (image : Image) (base : Word) : Arm64.Program :=
  match image with
  | .wrapper => Crypto.BlsG2MulNegX.ARM64.program base
  | .mul routine => routine.program (mulBase base)
  | .neg routine => routine.program (negBase base)

abbrev LinkedExecution (base : Word) :=
  Crypto.ARM64.Linked.LinkedExecution (fun image : Image => image.program base)

theorem replay_linked {base : Word} {routine : Image} {s t : Arm64.State}
    {ops : List Arm64.Instr} {events : List InstructionObservation}
    (path : Replay (routine.program base) s ops events t)
    (allowed : ops.all localInstruction = true) : LinkedExecution base s events t :=
  Crypto.ARM64.Linked.replay_linked (routine := routine) path allowed

theorem lift_mul {base : Word} {start out : Arm64.State} {events : List InstructionObservation}
    (path : BlsG2Mul.ARM64.LinkedExecution (mulBase base) start events out) :
    LinkedExecution base start events out := by
  induction path with
  | nil s live => exact .nil s live
  | @step before out instruction image events allowed running site fetched _ ih =>
    refine Crypto.ARM64.Linked.LinkedExecution.step
      (imageAt := fun which : Image => which.program base) (routine := .mul image)
      allowed running ?_ ?_ ih
    · exact site
    · exact fetched

theorem lift_neg {base : Word} {start out : Arm64.State} {events : List InstructionObservation}
    (path : BlsG2Neg.ARM64.LinkedExecution (negBase base) start events out) :
    LinkedExecution base start events out := by
  induction path with
  | nil s live => exact .nil s live
  | @step before out instruction image events allowed running site fetched _ ih =>
    have ok : Crypto.ARM64.Linked.Operation instruction := by
      cases allowed with
      | localStep h => exact .localStep h
      | call n => exact .call n
    exact Crypto.ARM64.Linked.LinkedExecution.step
      (imageAt := fun which : Image => which.program base) (routine := .neg image)
      ok running site fetched ih

#print axioms lift_mul
#print axioms lift_neg
end Crypto.BlsG2MulNegX.ARM64
