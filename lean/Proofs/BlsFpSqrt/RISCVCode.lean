import Models.BlsFpSqrtImage
import Proofs.Poly1305.RISCV64Code

namespace Crypto.BlsFpSqrt.RISCV64

open Crypto.Poly1305.RISCV64 (Op decodeChunk)

def region (first last : Nat) : List (Array UInt8) :=
  let indexed := riscvInstructions.foldl (fun (pc, code) instruction =>
    (pc + instruction.size, code ++ [(pc, instruction)])) (0, [])
  (indexed.2.filter fun (pc, _) => first ≤ pc && pc < last).map Prod.snd

def enter : List (Array UInt8) := region 0 0x2a
def squareArguments : List (Array UInt8) := region 0x2e 0x34
def compare : List (Array UInt8) := region 0x38 0x5c
def statusBranch : List (Array UInt8) := region 0x5c 0x60
def success : List (Array UInt8) := region 0x60 0x98
def failure : List (Array UInt8) := region 0x98 0xb8

theorem decoded : (riscvInstructions.mapM decodeChunk).isSome = true := by decide +kernel

end Crypto.BlsFpSqrt.RISCV64
