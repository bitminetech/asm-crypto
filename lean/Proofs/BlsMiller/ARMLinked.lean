import Proofs.BlsMillerDouble.ARMSites
import Proofs.BlsMillerAdd.ARMSites
import Proofs.BlsG2Add.ARMLinked
import Proofs.BlsFp2NegStandard.ARMEqual
import Proofs.BlsFp2MulFpStandard.ARMLinked

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000

namespace Crypto.BlsMiller.ARM64

open Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.Poly1305.ARM64 (Replay localInstruction)

def delta (k : Bool) (op : BlsMiller.Op) :=
  if k then BlsMillerAdd.ARM64.delta op else BlsMillerDouble.ARM64.delta op

def anchor (k : Bool) (base : Word) (op : BlsMiller.Op) := base + BitVec.ofInt 64 (delta k op)
def sumAnchor (base : Word) := base + BitVec.ofInt 64 BlsMillerAdd.Image.arm64G2AddDelta

def wrapper (k : Bool) :=
  if k then BlsMillerAdd.ARM64.program else BlsMillerDouble.ARM64.program

inductive Image (k : Bool) where
  | main
  | addition (dbl : k = false) (i : BlsFp2AddStandard.ARM64.Segment)
  | subtract (i : BlsFp2SubStandard.ARM64.Segment)
  | square (i : BlsFp2SquareStandard.ARM64.Image)
  | multiply
  | neg
  | scale (i : BlsFp2MulFpStandard.ARM64.Segment)
  | sum (add : k = true) (i : BlsG2Add.ARM64.Image)

def program (k : Bool) (base : Word) : Image k → Arm64.Program
  | .main => wrapper k base
  | .addition _ i => BlsFp2AddStandard.ARM64.program (anchor k base .add) i
  | .subtract i => BlsFp2SubStandard.ARM64.program (anchor k base .sub) i
  | .square i => i.program (anchor k base .square)
  | .multiply => BlsFp2MulStandard.ARM64.image (anchor k base .mul)
  | .neg => BlsFp2NegStandard.ARM64.program (anchor k base .neg)
  | .scale i => BlsFp2MulFpStandard.ARM64.program (anchor k base .scaleX) i
  | .sum _ i => i.program (sumAnchor base)

abbrev Path (k : Bool) (base : Word) := LinkedExecution (program k base)

variable {k : Bool} {base : Word} {s t : Arm64.State}
    {es : List InstructionObservation} {ops : List Arm64.Instr}

theorem scale_anchor (k : Bool) (base : Word) : anchor k base .scaleY = anchor k base .scaleX := by
  cases k <;> rfl

theorem lift_path {ι : Type} {child : ι → Arm64.Program} (embed : ι → Image k)
    (address : ∀ i, child i = program k base (embed i))
    (path : LinkedExecution child s es t) : Path k base s es t := by
  induction path with
  | nil s live => exact .nil s live
  | @step before out op image events allowed running site fetched _ ih =>
    rw [address] at site fetched
    exact .step (routine := embed image) allowed running site fetched ih

theorem lift_addition (dbl : k = false) (path : BlsFp2AddStandard.ARM64.Path (anchor k base .add) s es t) :
    Path k base s es t :=
  lift_path (Image.addition dbl) (fun _ => rfl) path

theorem lift_subtract (path : BlsFp2SubStandard.ARM64.Path (anchor k base .sub) s es t) :
    Path k base s es t :=
  lift_path (Image.subtract) (fun _ => rfl) path

theorem lift_square (path : BlsFp2SquareStandard.ARM64.Path (anchor k base .square) s es t) :
    Path k base s es t :=
  lift_path (Image.square) (fun _ => rfl) path

theorem lift_scale (path : BlsFp2MulFpStandard.ARM64.Path (anchor k base .scaleX) s es t) :
    Path k base s es t :=
  lift_path (Image.scale) (fun _ => rfl) path

theorem lift_sum (add : k = true) (path : BlsG2Add.ARM64.LinkedExecution (sumAnchor base) s es t) :
    Path k base s es t :=
  lift_path (Image.sum add) (fun _ => rfl) path

theorem replay_main (path : Replay (program k base .main) s ops es t)
    (allowed : ops.all localInstruction = true) : Path k base s es t :=
  replay_linked (routine := Image.main) path allowed

theorem replay_multiply (path : Replay (program k base .multiply) s ops es t)
    (allowed : ops.all localInstruction = true) : Path k base s es t :=
  replay_linked (routine := Image.multiply) path allowed

theorem replay_neg (path : Replay (program k base .neg) s ops es t)
    (allowed : ops.all localInstruction = true) : Path k base s es t :=
  replay_linked (routine := Image.neg) path allowed

#print axioms scale_anchor
#print axioms lift_path
#print axioms lift_addition
#print axioms lift_subtract
#print axioms lift_square
#print axioms lift_scale
#print axioms lift_sum
#print axioms replay_main
#print axioms replay_multiply
#print axioms replay_neg

end Crypto.BlsMiller.ARM64
