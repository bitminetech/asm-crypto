import Proofs.BlsG2Mul.ARMCalls
import Proofs.BlsG2Add.ARMLinked

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG2Mul.ARM64
open Crypto.ARM64.Imported Crypto.BlsG2MulProfileImage
open Crypto.X25519.Add (Word)
open Crypto.Poly1305.ARM64 (Replay localInstruction)

inductive Image where
  | wrapper
  | child (routine : BlsG2Add.ARM64.Image)

def addBase (base : Word) : Word := base + BitVec.ofInt 64 arm64AddDelta
def doubleBase (base : Word) : Word := base + BitVec.ofInt 64 arm64DoubleDelta

def Image.program (image : Image) (base : Word) : Arm64.Program :=
  match image with
  | .wrapper => Crypto.BlsG2Mul.ARM64.program base
  | .child routine => routine.program (addBase base)

theorem double_location (base : Word) :
    BlsG2Add.ARM64.doubleBase (addBase base) = doubleBase base := by
  unfold BlsG2Add.ARM64.doubleBase addBase doubleBase
  rw [BitVec.add_assoc]
  congr 1

abbrev LinkedExecution (base : Word) :=
  Crypto.ARM64.Linked.LinkedExecution (fun image : Image => image.program base)

theorem replay_linked {base : Word} {routine : Image} {s t : Arm64.State}
    {ops : List Arm64.Instr} {events : List InstructionObservation}
    (path : Replay (routine.program base) s ops events t)
    (allowed : ops.all localInstruction = true) : LinkedExecution base s events t :=
  Crypto.ARM64.Linked.replay_linked (routine := routine) path allowed

theorem lift_add {base : Word} {start out : Arm64.State} {events : List InstructionObservation}
    (path : BlsG2Add.ARM64.LinkedExecution (addBase base) start events out) :
    LinkedExecution base start events out := by
  induction path with
  | nil s live => exact .nil s live
  | @step before out instruction image events allowed running site fetched _ ih =>
    refine Crypto.ARM64.Linked.LinkedExecution.step
      (imageAt := fun which : Image => which.program base) (routine := .child image)
      allowed running ?_ ?_ ih
    · exact site
    · exact fetched

theorem lift_double {base : Word} {start out : Arm64.State} {events : List InstructionObservation}
    (path : BlsG2Double.ARM64.LinkedExecution (doubleBase base) start events out) :
    LinkedExecution base start events out := by
  rw [← double_location] at path
  exact lift_add (BlsG2Add.ARM64.lift_child path)

#print axioms lift_add
#print axioms lift_double
end Crypto.BlsG2Mul.ARM64
