import Models.KzgFrToBytesImage
import Proofs.KzgFrCanonical.RISCVCode

namespace Crypto.Kzg.FrToBytes.RISCV64

open Crypto.Poly1305.RISCV64 (Op decodeChunk)
open Crypto.X25519.Add.RISCV64 (scalar)

def beforeCall : List Op := Crypto.Kzg.FrCanonical.RISCV64.prologue ++
  [scalar (.add 9 0 10) 2, scalar (.add 10 0 2) 2]

def call : Op := .core (.core (.jal 1 (BitVec.ofInt 64 (riscvCanonicalDelta - riscvCallOffset))))

def encodeByte (base i : Nat) : List Op :=
  [scalar (.srli 6 5 (BitVec.ofNat 6 (8 * (7 - i)))) 4,
   scalar (.store .byte 6 9 (BitVec.ofNat 64 (base + i))) 4]

def encodeLimb (i : Nat) : List Op :=
  scalar (.load .double 5 2 (BitVec.ofNat 64 (8 * i))) 2 :: (List.range 8).flatMap (encodeByte (8 * (3 - i)))

def encodeCode : List Op := (List.range 4).flatMap encodeLimb
def afterCall : List Op := encodeCode ++ Crypto.Kzg.FrCanonical.RISCV64.epilogue
def program : List Op := beforeCall ++ [call] ++ afterCall

theorem call_offset : (beforeCall.map Op.width).sum = riscvCallOffset := by decide +kernel

set_option maxRecDepth 8192 in
theorem exact_program : riscvInstructions.mapM decodeChunk = some program := by
  decide +kernel

end Crypto.Kzg.FrToBytes.RISCV64
