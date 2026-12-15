import Proofs.P256PointLoad.ARMCall
import Proofs.P256ECDH.Code
import Proofs.P256PointMul.ARMLinked
import Proofs.P256PointAffine.ARMLinked

namespace Crypto.P256.ECDH.ARM64

open Arm64
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (routineImage)

def mulBase (base : BitVec 64) := base + BitVec.ofNat 64 ECDHImage.ARM64.mulTarget
def loadBase (base : BitVec 64) := base + BitVec.ofNat 64 ECDHImage.ARM64.loadTarget
def affineBase (base : BitVec 64) := base + BitVec.ofNat 64 ECDHImage.ARM64.affineTarget

inductive Image where
  | main
  | multiply (child : PointMul.ARM64.Image)
  | load (child : PointLoad.ARM64.Routine)
  | affine (child : PointAffine.ARM64.Image)

def imagesAt (base : BitVec 64) : Image → Program
  | .main => routineImage ECDHImage.ARM64.instructions base
  | .multiply child => PointMul.ARM64.imageAt (mulBase base) child
  | .load child => PointLoad.ARM64.imageAt (loadBase base) child
  | .affine child => PointAffine.ARM64.imageAt (affineBase base) child

theorem embed_load {base : BitVec 64} {s t : State} {events}
    (run : LinkedExecution (PointLoad.ARM64.imageAt (loadBase base)) s events t) :
    LinkedExecution (imagesAt base) s events t := by
  induction run with
  | nil s live => exact .nil s live
  | @step before after op image obs form live declared fetched rest ih =>
    exact @LinkedExecution.step Image (imagesAt base) before after op (.load image) obs
      form live declared fetched ih

theorem embed_mul {base : BitVec 64} {s t : State} {events}
    (run : LinkedExecution (PointMul.ARM64.imageAt (mulBase base)) s events t) :
    LinkedExecution (imagesAt base) s events t := by
  induction run with
  | nil s live => exact .nil s live
  | @step before after op image obs form live declared fetched rest ih =>
    exact @LinkedExecution.step Image (imagesAt base) before after op (.multiply image) obs
      form live declared fetched ih

theorem embed_affine {base : BitVec 64} {s t : State} {events}
    (run : LinkedExecution (PointAffine.ARM64.imageAt (affineBase base)) s events t) :
    LinkedExecution (imagesAt base) s events t := by
  induction run with
  | nil s live => exact .nil s live
  | @step before after op image obs form live declared fetched rest ih =>
    exact @LinkedExecution.step Image (imagesAt base) before after op (.affine image) obs
      form live declared fetched ih

end Crypto.P256.ECDH.ARM64
