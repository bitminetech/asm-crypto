import Proofs.Secp256k1LiftX.RISCVLayout
import Proofs.Secp256k1PointAdd.RISCVField
import Proofs.Secp256k1ModPow.RISCVReplay

namespace Crypto.Secp256k1.LiftX.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.Linked (Images Replay)
open Crypto.Secp256k1.ModPow.RISCV64 (liftProduct)


open Crypto.P256.PointLoad.ARM64 (FieldOp)
open LiftXImage.RISCV64 (powTarget mulTarget addTarget subTarget)

def powerBase (base : Addr) : Addr := base + BitVec.ofNat 64 powTarget

def fieldBase (base : Addr) : FieldOp → Addr
  | .mul => powerBase base + BitVec.ofNat 64 Crypto.Secp256k1.ModPow.RISCV64.multiplierOffset
  | .add => base + BitVec.ofNat 64 addTarget
  | .sub => base + BitVec.ofNat 64 subTarget

theorem linked_multiplier (base : Addr) : fieldBase base .mul = base + BitVec.ofNat 64 mulTarget := by
  simp only [fieldBase,powerBase,BitVec.add_assoc,← BitVec.ofNat_add,nested_offset]

inductive Image where
  | wrapper
  | field (op : FieldOp)
  | power

def imagesAt (base : Addr) : Images Image where
  bytes
    | .wrapper => LiftXImage.RISCV64.instructions
    | .power => Crypto.Secp256k1.ModPow.RISCV64.instructions
    | .field op => PointAdd.RISCV64.fieldImage op
  address
    | .wrapper => base
    | .power => powerBase base
    | .field op => fieldBase base op
  decoder
    | .power => Crypto.Secp256k1.ModPow.RISCV64.decodeChunk
    | .wrapper | .field .mul => fun chunk => (Crypto.Poly1305.RISCV64.decodeChunk chunk).map liftProduct
    | .field .add | .field .sub => fun chunk => (Crypto.AES128CTR.RISCV64.decodeChunk chunk).map .core

theorem embed_power {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Replay (Crypto.Secp256k1.ModPow.RISCV64.imagesAt (powerBase base)) s events t) :
    Replay (imagesAt base) s events t := by
  induction run with
  | nil => exact .nil _
  | @step before after image op tail fetched grants later ih =>
    cases image with
    | power => exact Replay.step (images := imagesAt base) (r := .power) fetched grants ih
    | multiply => exact Replay.step (images := imagesAt base) (r := .field .mul) fetched grants ih

end Crypto.Secp256k1.LiftX.RISCV64
