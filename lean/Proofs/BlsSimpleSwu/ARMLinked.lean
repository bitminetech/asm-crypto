import Proofs.BlsSimpleSwu.ARMArguments
import Proofs.BlsFp2Inverse.ARMLinked
import Proofs.BlsFpAdd.ARMEqual
import Proofs.BlsSwuG.ARMLinked
import Proofs.BlsFp2SquareStandard.ARMLinked
import Proofs.BlsFp2MulStandard.ARMEqual
import Proofs.BlsFp2AddStandard.ARMLinked
import Proofs.BlsFp2Sqrt.ARMLinked
import Proofs.BlsFp2Sgn0.ARMPath
import Proofs.BlsFp2NegStandard.ARMEqual

namespace Crypto.BlsSimpleSwu.ARM64

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (routineImage)

def squareAt (base : Address) := base + BitVec.ofInt 64 arm64SquareDelta
def mulAt (base : Address) := base + BitVec.ofInt 64 arm64MulDelta
def addAt (base : Address) := base + BitVec.ofInt 64 arm64AddDelta
def inverseAt (base : Address) := base + BitVec.ofInt 64 arm64InverseDelta
def negAt (base : Address) := base + BitVec.ofInt 64 arm64NegDelta
def scalarAt (base : Address) := base + BitVec.ofInt 64 arm64ScalarDelta
def curveAt (base : Address) := base + BitVec.ofInt 64 arm64CurveDelta
def sqrtAt (base : Address) := base + BitVec.ofInt 64 arm64SqrtDelta
def signAt (base : Address) := base + BitVec.ofInt 64 arm64SignDelta

inductive Image where
  | wrapper
  | inverse (image : BlsFp2Inverse.ARM64.Image)
  | scalar
  | curve (image : BlsSwuG.ARM64.Image)
  | square (image : BlsFp2SquareStandard.ARM64.Image)
  | multiply
  | add (image : BlsFp2AddStandard.ARM64.Segment)
  | sqrt (image : BlsFp2Sqrt.ARM64.Image)
  | sign (image : BlsFp2Sgn0.ARM64.Image)
  | negate

def imageAt (base : Address) : Image → Arm64.Program
  | .wrapper => routineImage arm64Instructions base
  | .inverse image => BlsFp2Inverse.ARM64.imageAt (inverseAt base) image
  | .scalar => BlsFpAdd.ARM64.program (scalarAt base)
  | .curve image => BlsSwuG.ARM64.imageAt (curveAt base) image
  | .square image => image.program (squareAt base)
  | .multiply => BlsFp2MulStandard.ARM64.image (mulAt base)
  | .add image => BlsFp2AddStandard.ARM64.program (addAt base) image
  | .sqrt image => BlsFp2Sqrt.ARM64.imageAt (sqrtAt base) image
  | .sign image => BlsFp2Sgn0.ARM64.imageAt (signAt base) image
  | .negate => BlsFp2NegStandard.ARM64.program (negAt base)

def CallSite.destination (base : Address) : CallSite → Address
  | .squareU => squareAt base
  | .scale => mulAt base
  | .squareZ => squareAt base
  | .denom => addAt base
  | .timesA => mulAt base
  | .invZA => inverseAt base
  | .exceptionX => mulAt base
  | .negB => negAt base
  | .invA => inverseAt base
  | .ratio => mulAt base
  | .invDen => inverseAt base
  | .plusOne => scalarAt base
  | .normalX => mulAt base
  | .curveOne => curveAt base
  | .rootOne => sqrtAt base
  | .secondX => mulAt base
  | .curveTwo => curveAt base
  | .rootTwo => sqrtAt base
  | .signU => signAt base
  | .signY => signAt base
  | .negY => negAt base

theorem call_destination (base : Address) (site : CallSite) :
    base + BitVec.ofNat 64 site.offset + BitVec.ofInt 64 (site.delta - site.offset) =
      site.destination base := by
  rw [BitVec.add_assoc]
  cases site <;> rfl

private theorem embed {α : Type} {base : Address} {child : α → Arm64.Program}
    (tag : α → Image) (agrees : ∀ part, imageAt base (tag part) = child part)
    {before after : Arm64.State} {events : List InstructionObservation}
    (run : LinkedExecution child before events after) : LinkedExecution (imageAt base) before events after := by
  induction run with
  | nil s live => exact .nil s live
  | @step s out op part trace permit live atPC loaded rest next =>
    exact .step (routine := tag part) permit live
      (by rw [agrees]; exact atPC) (by rw [agrees]; exact loaded) next

theorem embed_inverse {base : Address} {before after : Arm64.State} {events : List InstructionObservation}
    (run : LinkedExecution (BlsFp2Inverse.ARM64.imageAt (inverseAt base)) before events after) :
    LinkedExecution (imageAt base) before events after :=
  embed .inverse (fun _ => rfl) run

theorem embed_curve {base : Address} {before after : Arm64.State} {events : List InstructionObservation}
    (run : LinkedExecution (BlsSwuG.ARM64.imageAt (curveAt base)) before events after) :
    LinkedExecution (imageAt base) before events after :=
  embed .curve (fun _ => rfl) run

set_option maxRecDepth 16000 in
theorem embed_scalar {base : Address} {before after : Arm64.State} {events : List InstructionObservation}
    (run : Crypto.Poly1305.ARM64.Replay (BlsFpAdd.ARM64.program (scalarAt base))
      before BlsFpAdd.ARM64.code events after) :
    LinkedExecution (imageAt base) before events after :=
  Crypto.ARM64.Linked.replay_linked (routine := Image.scalar) run (by decide +kernel)

theorem embed_square {base : Address} {before after : Arm64.State} {events : List InstructionObservation}
    (run : LinkedExecution (fun image : BlsFp2SquareStandard.ARM64.Image => image.program (squareAt base)) before events after) :
    LinkedExecution (imageAt base) before events after :=
  embed .square (fun _ => rfl) run

theorem embed_mul {base : Address} {before after : Arm64.State} {events : List InstructionObservation}
    (run : LinkedExecution (BlsFp2MulStandard.ARM64.oneImage (mulAt base)) before events after) :
    LinkedExecution (imageAt base) before events after :=
  embed (fun _ => .multiply) (fun _ => rfl) run

theorem embed_add {base : Address} {before after : Arm64.State} {events : List InstructionObservation}
    (run : LinkedExecution (BlsFp2AddStandard.ARM64.program (addAt base)) before events after) :
    LinkedExecution (imageAt base) before events after :=
  embed .add (fun _ => rfl) run

theorem embed_sqrt {base : Address} {before after : Arm64.State} {events : List InstructionObservation}
    (run : LinkedExecution (BlsFp2Sqrt.ARM64.imageAt (sqrtAt base)) before events after) :
    LinkedExecution (imageAt base) before events after :=
  embed .sqrt (fun _ => rfl) run

theorem embed_sign {base : Address} {before after : Arm64.State} {events : List InstructionObservation}
    (run : LinkedExecution (BlsFp2Sgn0.ARM64.imageAt (signAt base)) before events after) :
    LinkedExecution (imageAt base) before events after :=
  embed .sign (fun _ => rfl) run

theorem embed_neg {base : Address} {before after : Arm64.State} {events : List InstructionObservation}
    (run : LinkedExecution (BlsFp2NegStandard.ARM64.linkedImage (negAt base)) before events after) :
    LinkedExecution (imageAt base) before events after :=
  embed (fun _ => .negate) (fun _ => rfl) run

#print axioms call_destination
#print axioms embed_inverse
#print axioms embed_curve
#print axioms embed_scalar
#print axioms embed_square
#print axioms embed_mul
#print axioms embed_add
#print axioms embed_sqrt
#print axioms embed_sign
#print axioms embed_neg

end Crypto.BlsSimpleSwu.ARM64
