import Proofs.BlsG1InSubgroup.ARMWrapperCode
import Proofs.BlsG1Mul.ARMStandardLinked
import Proofs.BlsFpMul.ARMStandardPublic
import Proofs.BlsFpAdd.ARMStandardEqual

set_option maxRecDepth 15000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1InSubgroup.ARM64

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsG1InSubgroup.Image

inductive ImageKind where
  | wrapper
  | scalar (image : BlsG1Mul.ARM64.Standard.Image)
  | product
  | sum

abbrev Word := BitVec 64

def scalarBase (base : Word) : Word := base + BitVec.ofInt 64 arm64MulPointDelta
def productBase (base : Word) : Word := base + BitVec.ofInt 64 arm64MulFieldDelta
def sumBase (base : Word) : Word := base + BitVec.ofInt 64 arm64AddFieldDelta

def wrapperImageAt (base : Word) : ImageKind → Arm64.Program
  | .wrapper => wrapperProgram base
  | .scalar image => image.program (scalarBase base)
  | .product => BlsFpMul.ARM64.StandardPublic.program (productBase base)
  | .sum => BlsFpAdd.ARM64.Standard.program (sumBase base)

theorem embed_scalar {base : Word} {s t : Arm64.State} {events : List InstructionObservation}
    (run : LinkedExecution (fun i : BlsG1Mul.ARM64.Standard.Image => i.program (scalarBase base)) s events t) :
    LinkedExecution (wrapperImageAt base) s events t := by
  induction run with
  | nil s live => exact .nil s live
  | @step before after op image trace allowed live declared fetched rest ih =>
    exact LinkedExecution.step (imageAt := wrapperImageAt base) (routine := .scalar image) allowed live declared fetched ih

end Crypto.BlsG1InSubgroup.ARM64
