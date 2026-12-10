import Proofs.BlsFpSqrt.ARMStandardEntry
import Proofs.BlsFpPow.ARMStandardLinked
namespace Crypto.BlsFpSqrt.ARM64.Standard
open Arm64 Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (routineImage)
inductive Image where | sqrt | power | multiply

def imageAt (base : Address) : Image → Program
  | .sqrt => routineImage Crypto.BlsFpSqrt.Standard.arm64Instructions base
  | .power => Crypto.BlsFpPow.ARM64.Standard.wrapperImage (powAt base)
  | .multiply => Crypto.BlsFpMul.ARM64.StandardPublic.program (mulAt base)

private def powerImage : Crypto.BlsFpPow.ARM64.Standard.Image → Image
  | .wrapper => .power
  | .product => .multiply

theorem nested_product_address (base : Address) :
    Crypto.BlsFpPow.ARM64.Standard.productBase (powAt base) = mulAt base := by
  rw [Crypto.BlsFpPow.ARM64.Standard.productBase, powAt, mulAt, BitVec.add_assoc]
  rfl

private theorem power_image (base : Address) (i : Crypto.BlsFpPow.ARM64.Standard.Image) :
    imageAt base (powerImage i) = Crypto.BlsFpPow.ARM64.Standard.imageAt (powAt base) i := by
  cases i
  · rfl
  · change Crypto.BlsFpMul.ARM64.StandardPublic.program (mulAt base) =
      Crypto.BlsFpMul.ARM64.StandardPublic.program (Crypto.BlsFpPow.ARM64.Standard.productBase (powAt base))
    rw [nested_product_address]

theorem embed_power {base : Address} {s out : State} {trace : List InstructionObservation}
    (run : LinkedExecution (Crypto.BlsFpPow.ARM64.Standard.imageAt (powAt base)) s trace out) :
    LinkedExecution (imageAt base) s trace out := by
  induction run with
  | nil s live => exact .nil s live
  | @step s out op routine trace permits live site loaded rest ih =>
    exact .step (routine := powerImage routine) permits live
      (by rw [power_image]; exact site) (by rw [power_image]; exact loaded) ih
end Crypto.BlsFpSqrt.ARM64.Standard
