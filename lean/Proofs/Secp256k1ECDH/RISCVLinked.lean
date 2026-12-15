import Proofs.Secp256k1LiftX.RISCVLinked
import Proofs.Secp256k1ECDH.Code
import Proofs.Secp256k1PointMul.RISCVLinked
import Proofs.Secp256k1PointAffine.RISCVLinked

namespace Crypto.Secp256k1.ECDH.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.Linked (Images Loaded Replay)

def liftBase (base : Addr) := base + BitVec.ofNat 64 ECDHImage.RISCV64.loadTarget
def mulBase (base : Addr) := base + BitVec.ofNat 64 ECDHImage.RISCV64.mulTarget
def affineBase (base : Addr) := base + BitVec.ofNat 64 ECDHImage.RISCV64.affineTarget

inductive Image where
  | main
  | lift (child : LiftX.RISCV64.Image)
  | multiply (child : PointMul.RISCV64.Image)
  | affine (child : PointAffine.RISCV64.Image)

def imagesAt (base : Addr) : Images Image where
  bytes
    | .main => ECDHImage.RISCV64.instructions
    | .lift child => (LiftX.RISCV64.imagesAt (liftBase base)).bytes child
    | .multiply child => (PointMul.RISCV64.imagesAt (mulBase base)).bytes child
    | .affine child => (PointAffine.RISCV64.imagesAt (affineBase base)).bytes child
  address
    | .main => base
    | .lift child => (LiftX.RISCV64.imagesAt (liftBase base)).address child
    | .multiply child => (PointMul.RISCV64.imagesAt (mulBase base)).address child
    | .affine child => (PointAffine.RISCV64.imagesAt (affineBase base)).address child
  decoder
    | .main => decodeChunk
    | .lift child => (LiftX.RISCV64.imagesAt (liftBase base)).decoder child
    | .multiply child => (PointMul.RISCV64.imagesAt (mulBase base)).decoder child
    | .affine child => (PointAffine.RISCV64.imagesAt (affineBase base)).decoder child

theorem Loaded.restrict_lift {base : Addr} {s : CPU} (code : Loaded (imagesAt base) s.mem) :
    Loaded (LiftX.RISCV64.imagesAt (liftBase base)) s.mem :=
  ⟨fun child => code.bytes (.lift child), fun child => code.readOnly (.lift child)⟩

theorem Loaded.restrict_mul {base : Addr} {s : CPU} (code : Loaded (imagesAt base) s.mem) :
    Loaded (PointMul.RISCV64.imagesAt (mulBase base)) s.mem :=
  ⟨fun child => code.bytes (.multiply child), fun child => code.readOnly (.multiply child)⟩

theorem Loaded.restrict_affine {base : Addr} {s : CPU} (code : Loaded (imagesAt base) s.mem) :
    Loaded (PointAffine.RISCV64.imagesAt (affineBase base)) s.mem :=
  ⟨fun child => code.bytes (.affine child), fun child => code.readOnly (.affine child)⟩

theorem embed_lift {base : Addr} {s t : CPU} {events}
    (run : Replay (LiftX.RISCV64.imagesAt (liftBase base)) s events t) :
    Replay (imagesAt base) s events t := by
  induction run with
  | nil => exact .nil _
  | @step before after image op tail fetched grants later ih =>
    exact Replay.step (images := imagesAt base) (r := .lift image) fetched grants ih

theorem embed_mul {base : Addr} {s t : CPU} {events}
    (run : Replay (PointMul.RISCV64.imagesAt (mulBase base)) s events t) :
    Replay (imagesAt base) s events t := by
  induction run with
  | nil => exact .nil _
  | @step before after image op tail fetched grants later ih =>
    exact Replay.step (images := imagesAt base) (r := .multiply image) fetched grants ih

theorem embed_affine {base : Addr} {s t : CPU} {events}
    (run : Replay (PointAffine.RISCV64.imagesAt (affineBase base)) s events t) :
    Replay (imagesAt base) s events t := by
  induction run with
  | nil => exact .nil _
  | @step before after image op tail fetched grants later ih =>
    exact Replay.step (images := imagesAt base) (r := .affine image) fetched grants ih

end Crypto.Secp256k1.ECDH.RISCV64
