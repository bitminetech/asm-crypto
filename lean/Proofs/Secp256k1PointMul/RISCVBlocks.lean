import Proofs.Secp256k1PointMul.RISCVLinked

namespace Crypto.Secp256k1.PointMul.RISCV64

open Crypto.X25519.Invert.RISCV64 (Op)
open PointMulImage.RISCV64
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)

set_option maxRecDepth 18000
set_option maxHeartbeats 11000000

def span (start count : Nat) : List Op :=
  (((instructions.drop start).take count).mapM decodeChunk).getD []

def enter : List Op := span 0 59
def doubleArguments : List Op := span 59 2
def addArguments : List Op := span 62 3
def inspect : List Op := span 66 5
def mask : List Op := span 71 3
def select : List Op := span 74 10
def latch : List Op := span 84 2
def leave : List Op := instructions.drop 86 |>.mapM decodeChunk |>.getD []

def decodeAt := instructionAt (decodeSequence decodeChunk Op.width (byteLength instructions) 0 instructions)

def callDouble : Op := .core (Crypto.AES128CTR.RISCV64.aesCall (BitVec.ofNat 64 (doubleTarget - doubleSite)))
def callAdd : Op := .core (Crypto.AES128CTR.RISCV64.aesCall (BitVec.ofNat 64 (addTarget - addSite)))

theorem layout_spans :
    (instructions.mapM decodeChunk = some
      (enter ++ doubleArguments ++ [callDouble] ++ addArguments ++ [callAdd] ++ inspect ++ mask ++ select ++ latch ++ leave)) ∧
      decodeAt doubleSite = some callDouble ∧ decodeAt addSite = some callAdd := by decide +kernel

end Crypto.Secp256k1.PointMul.RISCV64
