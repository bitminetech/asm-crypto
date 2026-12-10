import Proofs.BlsG1Mul.ARMStandardCalls
import Proofs.BlsG1Add.ARMStandardLinked
import Proofs.ARM64.LinkedExecution

set_option autoImplicit false
set_option maxRecDepth 12000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.BlsG1MulStandardImage
open Crypto.ARM64.Imported (InstructionObservation instructionObservation)
open Crypto.Poly1305.ARM64 (LinkedOperation routineImage)
open Crypto.ChaCha20.ARM64 (execute)

def addBase (base : BitVec 64) := base + BitVec.ofInt 64 arm64AddDelta
def doubleBase (base : BitVec 64) := base + BitVec.ofInt 64 arm64DoubleDelta

inductive Image where
  | wrapper
  | add (image : Crypto.BlsG1Add.Standard.ARM64.Image)
  | double (image : Crypto.BlsG1Double.Standard.ARM64.Image)

def Image.program (image : Image) (base : BitVec 64) : Program :=
  match image with
  | .wrapper => Crypto.BlsG1Mul.ARM64.Standard.program base
  | .add image => image.program (addBase base)
  | .double image => image.program (doubleBase base)

inductive Operation : Instr → Prop where
  | common {op} (allowed : LinkedOperation op) : Operation op
  | pure {op} (effect : Crypto.ARM64.Linked.PureOperation op) : Operation op

inductive LinkedExecution (base : BitVec 64) : State → List InstructionObservation → State → Prop where
  | nil (s : State) (running : s.status = .Running) : LinkedExecution base s [] s
  | step {s out : State} {op : Instr} {routine : Image} {events : List InstructionObservation}
      (allowed : Operation op) (running : s.status = .Running)
      (site : (routine.program base).fetch s.pc = some op)
      (fetched : (routine.program base).fetchMem s.mem s.pc = some op)
      (rest : LinkedExecution base (execute op s) events out) :
      LinkedExecution base s (instructionObservation op s :: events) out

theorem LinkedExecution.append {base : BitVec 64} {s t out : State} {first last : List InstructionObservation}
    (one : LinkedExecution base s first t) (other : LinkedExecution base t last out) :
    LinkedExecution base s (first ++ last) out := by
  induction one with
  | nil => exact other
  | step allowed running site fetched _ ih => exact .step allowed running site fetched (ih other)

theorem embed_add {base : BitVec 64} {s t : State} {events : List InstructionObservation}
    (run : Crypto.BlsG1Add.Standard.ARM64.LinkedExecution (addBase base) s events t) :
    LinkedExecution base s events t := by
  induction run with
  | nil s live => exact .nil s live
  | @step before after op image obs form live declared fetched rest ih =>
    exact @LinkedExecution.step base before after op (.add image) obs (.common form) live declared fetched ih

theorem embed_double {base : BitVec 64} {s t : State} {events : List InstructionObservation}
    (run : Crypto.BlsG1Double.Standard.ARM64.LinkedExecution (doubleBase base) s events t) :
    LinkedExecution base s events t := by
  induction run with
  | nil s live => exact .nil s live
  | @step before after op image obs form live declared fetched rest ih =>
    exact @LinkedExecution.step base before after op (.double image) obs (.common form) live declared fetched ih

#print axioms embed_add
#print axioms embed_double
end Crypto.BlsG1Mul.ARM64.Standard
