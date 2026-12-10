import Models.Ed25519FreezeImage
import Proofs.X25519Add.RISCV64Program

namespace Crypto.Ed25519.Freeze.RISCV64

open Crypto.RISCV64 (Reg)
open Crypto.Poly1305.RISCV64 (Op decodeChunk)
open Crypto.X25519.Add.RISCV64 (scalar)

def loads : List Op :=
  [scalar (.load .double 13 10 0) 2, scalar (.load .double 14 10 8) 2,
   scalar (.load .double 15 10 16) 2, scalar (.load .double 16 10 24) 4, scalar (.addi 6 0 19) 2]

def fold : List Op :=
  [scalar (.srli 5 16 63) 4,
   scalar (.slli 16 16 1) 2, scalar (.srli 16 16 1) 4,
   .mul false 5 5 6,
   scalar (.add 13 13 5) 2, .sltu 5 13 5,
   scalar (.add 14 14 5) 2, .sltu 5 14 5,
   scalar (.add 15 15 5) 2, .sltu 5 15 5, scalar (.add 16 16 5) 2]

def addOffset : List Op :=
  [scalar (.addi 28 13 19) 4, .sltu 5 28 13,
   scalar (.add 29 14 5) 4, .sltu 5 29 5,
   scalar (.add 30 15 5) 4, .sltu 5 30 5, scalar (.add 31 16 5) 4]

def selectLimb (dst src : Reg) : List Op :=
  [scalar (.xor 5 dst src) 4, scalar (.and 5 5 6) 4, scalar (.xor dst dst 5) 4]

def select : List Op :=
  [scalar (.srli 6 31 63) 4, .core (.core (.sub 6 0 6)),
   scalar (.slli 31 31 1) 2, scalar (.srli 31 31 1) 4] ++
   selectLimb 13 28 ++ selectLimb 14 29 ++ selectLimb 15 30 ++ selectLimb 16 31

def stores : List Op :=
  [scalar (.store .double 13 11 0) 2, scalar (.store .double 14 11 8) 2,
   scalar (.store .double 15 11 16) 2, scalar (.store .double 16 11 24) 4]

def success : Op := scalar (.addi 10 0 0) 2

def program : List Op := loads ++ fold ++ fold ++ addOffset ++ select ++ stores ++ [success, scalar .ret 2]

set_option maxRecDepth 8192 in
theorem exact_program : riscvInstructions.mapM decodeChunk = some program := by decide +kernel

end Crypto.Ed25519.Freeze.RISCV64
