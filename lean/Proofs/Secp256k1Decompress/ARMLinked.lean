import Proofs.Secp256k1Decompress.Code
import Proofs.Secp256k1LiftX.ARMLinked
import Proofs.Secp256k1PointAffine.ARMLinked

namespace Crypto.Secp256k1.Decompress.ARM64

open Arm64
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (routineImage)

def liftBase (base : BitVec 64) := base + BitVec.ofNat 64 DecompressImage.ARM64.liftTarget
def affineBase (base : BitVec 64) := base + BitVec.ofNat 64 DecompressImage.ARM64.affineTarget

inductive Image where
  | main
  | lift (child : LiftX.ARM64.Image)
  | affine (child : PointAffine.ARM64.Image)

def imagesAt (base : BitVec 64) : Image → Program
  | .main => routineImage DecompressImage.ARM64.instructions base
  | .lift child => LiftX.ARM64.imageAt (liftBase base) child
  | .affine child => PointAffine.ARM64.imageAt (affineBase base) child

theorem embed_lift {base : BitVec 64} {s t : State} {events}
    (run : LinkedExecution (LiftX.ARM64.imageAt (liftBase base)) s events t) :
    LinkedExecution (imagesAt base) s events t := by
  induction run with
  | nil s live => exact .nil s live
  | @step before after op image obs form live declared fetched rest ih =>
    exact @LinkedExecution.step Image (imagesAt base) before after op (.lift image) obs
      form live declared fetched ih

theorem embed_affine {base : BitVec 64} {s t : State} {events}
    (run : LinkedExecution (PointAffine.ARM64.imageAt (affineBase base)) s events t) :
    LinkedExecution (imagesAt base) s events t := by
  induction run with
  | nil s live => exact .nil s live
  | @step before after op image obs form live declared fetched rest ih =>
    exact @LinkedExecution.step Image (imagesAt base) before after op (.affine image) obs
      form live declared fetched ih

end Crypto.Secp256k1.Decompress.ARM64
