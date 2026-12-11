import Models.KzgFrNegImage
import Proofs.X25519Add.RISCV64Program

namespace Crypto.KzgFrNeg.RISCV64

open Crypto.RISCV64 (Reg Addr)
open Crypto.Poly1305.RISCV64 (Op decodeChunk)
open Crypto.X25519.Add.RISCV64 (scalar)

def loads : List Op :=
  [scalar (.load .double 13 10 0) 2, scalar (.load .double 14 10 8) 2,
   scalar (.load .double 15 10 16) 2, scalar (.load .double 12 10 24) 2]

def testZero : List Op :=
  [scalar (.or 6 13 14) 4, scalar (.or 6 6 15) 4, scalar (.or 6 6 12) 4,
   .sltu 6 0 6, .core (.core (.sub 6 0 6))]

def locate : List Op :=
  [scalar (.auipc 16 0x4000) 4, scalar (.addi 16 16 0x4ec) 4, scalar (.addi 7 0 0) 2]

def word (input : Reg) (offset : Addr) : List Op :=
  [scalar (.load .double 28 16 offset) 4,
   .sltu 29 28 input, .core (.core (.sub 28 28 input)), .sltu 30 28 7,
   .core (.core (.sub 28 28 7)), scalar (.or 7 29 30) 4,
   scalar (.and 28 28 6) 4, scalar (.store .double 28 11 offset) 4]

def body : List Op := word 13 0 ++ word 14 8 ++ word 15 16 ++ word 12 24

def clearStatus : Op := scalar (.addi 10 0 0) 2

def program : List Op := loads ++ testZero ++ locate ++ body ++ [clearStatus, scalar .ret 2]

set_option maxRecDepth 8192 in
theorem exact_program : riscvInstructions.mapM decodeChunk = some program := by decide +kernel

end Crypto.KzgFrNeg.RISCV64
