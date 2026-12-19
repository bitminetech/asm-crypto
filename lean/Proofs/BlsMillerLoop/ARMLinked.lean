import Proofs.BlsMillerLoop.ARMEffects
import Proofs.BlsMillerLoop.ARMImage

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

def lineBase (base : Word) := base + BitVec.ofInt 64 arm64MulLineDelta
def squareBase (base : Word) := base + BitVec.ofInt 64 arm64SquareDelta
def stepBase (add : Bool) (base : Word) :=
  base + BitVec.ofInt 64 (if add then arm64AddDelta else arm64DoubleDelta)

inductive Piece where
  | wrapper
  | line (image : BlsFp12MulLineStandard.ARM64.Image)
  | square (image : BlsFp12Square.ARM64.Image)
  | point (add : Bool) (image : BlsMiller.ARM64.Image add)

def programAt (base : Word) : Piece → Arm64.Program
  | .wrapper => program base
  | .line i => BlsFp12MulLineStandard.ARM64.imageAt (lineBase base) i
  | .square i => BlsFp12Square.ARM64.imageAt (squareBase base) i
  | .point add i => BlsMiller.ARM64.program add (stepBase add base) i

abbrev Path (base : Word) := LinkedExecution (programAt base)

variable {base : Word} {s t : Arm64.State} {es : List InstructionObservation}

attribute [local irreducible] Arm64.Program.fetch Arm64.Program.fetchMem

theorem lift_path {ι : Type} {child : ι → Arm64.Program} (embed : ι → Piece)
    (address : ∀ i, child i = programAt base (embed i))
    (path : LinkedExecution child s es t) : Path base s es t := by
  induction path with
  | nil s live => exact .nil s live
  | @step before out op image events allowed running site fetched _ ih =>
    rw [address] at site fetched
    exact .step (routine := embed image) allowed running site fetched ih

theorem lift_point {add : Bool}
    (path : BlsMiller.ARM64.Path add (stepBase add base) s es t) : Path base s es t :=
  lift_path (.point add) (fun _ => rfl) path

theorem lift_square
    (path : LinkedExecution (BlsFp12Square.ARM64.imageAt (squareBase base)) s es t) :
    Path base s es t :=
  lift_path .square (fun _ => rfl) path

theorem lift_line
    (path : LinkedExecution (BlsFp12MulLineStandard.ARM64.imageAt (lineBase base)) s es t) :
    Path base s es t :=
  lift_path .line (fun _ => rfl) path

#print axioms lift_path
#print axioms lift_point
#print axioms lift_square
#print axioms lift_line

end Crypto.BlsMillerLoop.ARM64
