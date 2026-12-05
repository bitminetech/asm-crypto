import Proofs.BlsFp6Mul.ARMLinked
import Proofs.BlsFp2MulNr.ARMPath

namespace Crypto.BlsFp6Mul.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (LinkedOperation)

def Image.ofNonresidue : Crypto.BlsFp2MulNr.ARM64.Image → Image
  | .wrapper => .nonresidue
  | .addition => .scalarAdd
  | .subtract => .scalarSub

theorem nonresidue_program (base : Word) (image : Crypto.BlsFp2MulNr.ARM64.Image) :
    (Image.ofNonresidue image).program base = image.program (base + BitVec.ofInt 64 arm64NrDelta) := by
  cases image <;> rfl

theorem lift_nonresidue {base : Word} {start out : Arm64.State} {events : List InstructionObservation}
    (path : Crypto.BlsFp2MulNr.ARM64.LinkedExecution (base + BitVec.ofInt 64 arm64NrDelta) start events out) :
    LinkedExecution base start events out := by
  induction path with
  | nil s live => exact .nil s live
  | @step before out instruction image events allowed running site fetched rest ih =>
    exact .step (routine := Image.ofNonresidue image) allowed running
      (by rw [nonresidue_program]; exact site) (by rw [nonresidue_program]; exact fetched) ih

end Crypto.BlsFp6Mul.ARM64
