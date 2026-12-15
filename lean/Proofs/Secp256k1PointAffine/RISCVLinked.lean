import Proofs.Secp256k1PointAffine.Code
import Proofs.Secp256k1ModPow.RISCVReplay

namespace Crypto.Secp256k1.PointAffine.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.Linked (Images Replay)
open Crypto.Secp256k1.ModPow.RISCV64 (liftProduct)

abbrev PowerImage := Crypto.Secp256k1.ModPow.RISCV64.Image

def powerBase (base : Addr) : Addr := base + BitVec.ofNat 64 powerOffset

def multiplyBase (base : Addr) : Addr := base + BitVec.ofNat 64 multiplyOffset

inductive Image where
  | wrapper
  | leaf (image : PowerImage)

def imagesAt (base : Addr) : Images Image where
  bytes
    | .wrapper => PointAffineImage.RISCV64.instructions
    | .leaf image => (Crypto.Secp256k1.ModPow.RISCV64.imagesAt (powerBase base)).bytes image
  address
    | .wrapper => base
    | .leaf image => (Crypto.Secp256k1.ModPow.RISCV64.imagesAt (powerBase base)).address image
  decoder
    | .wrapper => fun chunk => (Crypto.Poly1305.RISCV64.decodeChunk chunk).map liftProduct
    | .leaf image => (Crypto.Secp256k1.ModPow.RISCV64.imagesAt (powerBase base)).decoder image

theorem linked_multiplier (base : Addr) : (imagesAt base).address (.leaf .multiply) = multiplyBase base := by
  change powerBase base + BitVec.ofNat 64 Crypto.Secp256k1.ModPow.RISCV64.multiplierOffset = _
  unfold powerBase multiplyBase
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, nested_offset]

theorem embed_power {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Replay (Crypto.Secp256k1.ModPow.RISCV64.imagesAt (powerBase base)) s events t) :
    Replay (imagesAt base) s events t := by
  induction run with
  | nil => exact .nil _
  | @step before after image op tail fetched grants later ih =>
    exact Replay.step (images := imagesAt base) (r := .leaf image) fetched grants ih

end Crypto.Secp256k1.PointAffine.RISCV64
