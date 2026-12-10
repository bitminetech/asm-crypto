import Proofs.BlsG1Uncompress.ARMEntry
import Proofs.BlsFpFromBytes.ARMStandardReject
import Proofs.BlsFpSqrt.ARMStandardInvocation
import Proofs.BlsFpSignBit.ARMStandardPath
import Proofs.BlsFpAdd.ARMStandardEqual
import Proofs.BlsFpNeg.ARM64StandardEqual

namespace Crypto.BlsG1Uncompress.ARM64

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (routineImage)

abbrev Address := BitVec 64

def fromBytesAt (base : Address) := base + BitVec.ofInt 64 arm64FromBytesDelta
def mulAt (base : Address) := base + BitVec.ofInt 64 arm64MulDelta
def addAt (base : Address) := base + BitVec.ofInt 64 arm64AddDelta
def sqrtAt (base : Address) := base + BitVec.ofInt 64 arm64SqrtDelta
def signAt (base : Address) := base + BitVec.ofInt 64 arm64SignBitDelta
def negAt (base : Address) := base + BitVec.ofInt 64 arm64NegDelta

inductive Image where
  | wrapper
  | fromBytes (image : Crypto.BlsFpFromBytes.StandardARM64.Image)
  | multiply
  | add
  | sqrt (image : Crypto.BlsFpSqrt.ARM64.Standard.Image)
  | sign (image : Crypto.BlsFpSignBit.ARM64.StandardCall.Image)
  | negate

def imageAt (base : Address) : Image → Arm64.Program
  | .wrapper => routineImage arm64Instructions base
  | .fromBytes image => Crypto.BlsFpFromBytes.StandardARM64.imageAt (fromBytesAt base) image
  | .multiply => Crypto.BlsFpMul.ARM64.StandardPublic.program (mulAt base)
  | .add => Crypto.BlsFpAdd.ARM64.Standard.program (addAt base)
  | .sqrt image => Crypto.BlsFpSqrt.ARM64.Standard.imageAt (sqrtAt base) image
  | .sign image => Crypto.BlsFpSignBit.ARM64.StandardCall.imageAt (signAt base) image
  | .negate => Crypto.BlsFpNeg.ARM64.Standard.Actual.image (negAt base)

private theorem embed {α : Type} {base : Address} {child : α → Arm64.Program}
    (tag : α → Image) (agrees : ∀ part, imageAt base (tag part) = child part)
    {before after : Arm64.State} {events : List InstructionObservation}
    (run : LinkedExecution child before events after) : LinkedExecution (imageAt base) before events after := by
  induction run with
  | nil s live => exact .nil s live
  | @step s out op part trace permit live atPC loaded rest next =>
    exact .step (routine := tag part) permit live
      (by rw [agrees]; exact atPC) (by rw [agrees]; exact loaded) next

theorem embed_parse {base : Address} {before after : Arm64.State} {events : List InstructionObservation}
    (run : LinkedExecution (Crypto.BlsFpFromBytes.StandardARM64.imageAt (fromBytesAt base)) before events after) :
    LinkedExecution (imageAt base) before events after :=
  embed .fromBytes (fun _ => rfl) run

theorem embed_sqrt {base : Address} {before after : Arm64.State} {events : List InstructionObservation}
    (run : LinkedExecution (Crypto.BlsFpSqrt.ARM64.Standard.imageAt (sqrtAt base)) before events after) :
    LinkedExecution (imageAt base) before events after :=
  embed .sqrt (fun _ => rfl) run

theorem embed_sign {base : Address} {before after : Arm64.State} {events : List InstructionObservation}
    (run : LinkedExecution (Crypto.BlsFpSignBit.ARM64.StandardCall.imageAt (signAt base)) before events after) :
    LinkedExecution (imageAt base) before events after :=
  embed .sign (fun _ => rfl) run

end Crypto.BlsG1Uncompress.ARM64
