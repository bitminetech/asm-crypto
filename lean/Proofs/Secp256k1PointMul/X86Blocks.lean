import Proofs.Secp256k1PointMul.X86Linked
import Proofs.P256ModPow.X86Code

namespace Crypto.Secp256k1.PointMul.X86_64

open X86
open PointMulImage.X86_64
open Crypto.Poly1305.X86_64 (operationChecked)
open Crypto.X25519.Invert.X86_64 (isVariableShift)
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)

set_option maxRecDepth 18000
set_option maxHeartbeats 11000000

def span (start count : Nat) : List Instr :=
  (((instructions.drop start).take count).mapM decodeChunk).getD []

def enter : List Instr := span 0 51
def doubleArguments : List Instr := span 51 2
def addArguments : List Instr := span 54 3
def inspect : List Instr := span 58 5
def mask : List Instr := span 63 3
def select : List Instr := span 66 9
def latch : List Instr := span 75 2
def leave : List Instr := span 77 34

def decodeAt := instructionAt (decodeSequence decodeChunk Instr.len (byteLength instructions) 0 instructions)

def callDouble : Instr := ⟨.call (.rel (BitVec.ofNat 64 (doubleTarget - doubleSite - 5))), 5⟩
def callAdd : Instr := ⟨.call (.rel (BitVec.ofNat 64 (addTarget - addSite - 5))), 5⟩

theorem layout_spans :
    (instructions.mapM decodeChunk = some
      (enter ++ doubleArguments ++ [callDouble] ++ addArguments ++ [callAdd] ++ inspect ++ mask ++ select ++ latch ++ leave)) ∧
      decodeAt doubleSite = some callDouble ∧ decodeAt addSite = some callAdd := by decide +kernel

end Crypto.Secp256k1.PointMul.X86_64
