import Proofs.BlsFp2Inverse.ARMEntry
import Proofs.BlsFpInverse.ARMStandardLinked
import Proofs.BlsFpAdd.ARMStandardEqual
import Proofs.BlsFpNeg.ARM64StandardActualReplay

namespace Crypto.BlsFp2Inverse.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (routineImage)

abbrev LinkedAddress := BitVec 64

def operationAt (op : Operation) (base : LinkedAddress) : LinkedAddress :=
  base + BitVec.ofInt 64 op.armDelta

def inverseAt (base : LinkedAddress) : LinkedAddress := operationAt .inverse base

inductive Image where
  | wrapper | multiply | add | inverse | power | negate

def imageAt (base : LinkedAddress) : Image → Program
  | .wrapper => routineImage arm64Instructions base
  | .multiply => Crypto.BlsFpMul.ARM64.StandardPublic.program (operationAt .multiply base)
  | .add => Crypto.BlsFpAdd.ARM64.Standard.program (operationAt .add base)
  | .inverse => Crypto.BlsFpInverse.ARM64.Standard.imageAt (inverseAt base) .inverse
  | .power => Crypto.BlsFpInverse.ARM64.Standard.imageAt (inverseAt base) .power
  | .negate => Crypto.BlsFpNeg.ARM64.Standard.Actual.image (operationAt .negate base)

private def inverseImage : Crypto.BlsFpInverse.ARM64.Standard.Image → Image
  | .inverse => .inverse
  | .power => .power
  | .multiply => .multiply

theorem nested_product_address (base : LinkedAddress) :
    Crypto.BlsFpInverse.ARM64.Standard.mulAt (inverseAt base) = operationAt .multiply base := by
  unfold Crypto.BlsFpInverse.ARM64.Standard.mulAt Crypto.BlsFpPow.ARM64.Standard.productBase
    Crypto.BlsFpInverse.ARM64.Standard.powAt inverseAt operationAt
  simp only [BitVec.add_assoc]
  rfl

private theorem inverse_image (base : LinkedAddress) (i : Crypto.BlsFpInverse.ARM64.Standard.Image) :
    imageAt base (inverseImage i) = Crypto.BlsFpInverse.ARM64.Standard.imageAt (inverseAt base) i := by
  cases i
  · rfl
  · rfl
  · change Crypto.BlsFpMul.ARM64.StandardPublic.program (operationAt .multiply base) =
      Crypto.BlsFpMul.ARM64.StandardPublic.program (Crypto.BlsFpInverse.ARM64.Standard.mulAt (inverseAt base))
    rw [nested_product_address]

theorem embed_inverse {base : LinkedAddress} {s out : State} {trace : List InstructionObservation}
    (run : LinkedExecution (Crypto.BlsFpInverse.ARM64.Standard.imageAt (inverseAt base)) s trace out) :
    LinkedExecution (imageAt base) s trace out := by
  induction run with
  | nil s live => exact .nil s live
  | @step s out op routine trace permits live site loaded rest ih =>
    exact .step (routine := inverseImage routine) permits live
      (by rw [inverse_image]; exact site) (by rw [inverse_image]; exact loaded) ih

end Crypto.BlsFp2Inverse.ARM64
