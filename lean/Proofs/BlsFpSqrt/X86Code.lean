import Models.BlsFpSqrtImage
import Proofs.BlsFpFromBytes.X86Code
import Proofs.KzgFrMul.X86Code

namespace Crypto.BlsFpSqrt.X86_64

open X86
open Crypto.Keccak256 (byteLength)

def decodeChunk (bytes : Array UInt8) : Option Instr :=
  if bytes = #[0x75, 0x6f] then some ⟨.jcc .ne 111#64, 2⟩
  else (Crypto.BlsFpFromBytes.X86_64.decodeChunk bytes).or
    (Crypto.Kzg.FrMul.X86_64.decodeChunk bytes)

def region (first last : Nat) : List (Array UInt8) :=
  let indexed := x86Instructions.foldl (fun (pc, code) instruction =>
    (pc + instruction.size, code ++ [(pc, instruction)])) (0, [])
  (indexed.2.filter fun (pc, _) => first ≤ pc && pc < last).map Prod.snd

def enter : List (Array UInt8) := region 0 0x1f
def squareArguments : List (Array UInt8) := region 0x24 0x31
def compare : List (Array UInt8) := region 0x36 0xaa
def statusBranch : List (Array UInt8) := region 0xaa 0xac
def success : List (Array UInt8) := region 0xac 0x11b
def failure : List (Array UInt8) := region 0x11b 0x12f

theorem decoded : (x86Instructions.mapM decodeChunk).isSome = true := by decide +kernel

end Crypto.BlsFpSqrt.X86_64
