import Models.BlsFpToBytesStandardImage
import Proofs.BlsFpCanonical.RISCVStandardCode

namespace Crypto.BlsFpToBytes.RISCV64.StandardCall

open Crypto.BlsFpToBytes.Standard
open Crypto.Poly1305.RISCV64 (Op decodeChunk)
open Crypto.X25519.Add.RISCV64 (scalar)

def beforeCall : List Op := Crypto.BlsFpCanonical.RISCV64.StandardCall.prologue ++
  [scalar (.add 9 0 11) 2, scalar (.addi 0 0 0) 2, scalar (.add 11 0 2) 2]

def call : Op := .core (.core (.jal 1 (BitVec.ofInt 64 (riscvCanonicalDelta - riscvCallOffset))))

def encodeByte (offset index : Nat) : List Op :=
  [scalar (.srli 6 5 (BitVec.ofNat 6 (8 * (7 - index)))) 4,
   scalar (.store .byte 6 9 (BitVec.ofNat 64 (offset + index))) 4]

def encodeLimb (index : Nat) : List Op :=
  scalar (.load .double 5 2 (BitVec.ofNat 64 (8 * index))) 2 ::
    (List.range 8).flatMap (encodeByte (8 * (5 - index)))

def encodeCode : List Op := (List.range 6).flatMap encodeLimb
def afterCall : List Op := encodeCode ++ Crypto.BlsFpCanonical.RISCV64.StandardCall.epilogue
def program : List Op := beforeCall ++ [call] ++ afterCall

theorem call_offset : (beforeCall.map Op.width).sum = riscvCallOffset := by decide +kernel

set_option maxRecDepth 12000 in
theorem exact_program : riscvInstructions.mapM decodeChunk = some program := by decide +kernel

end Crypto.BlsFpToBytes.RISCV64.StandardCall
