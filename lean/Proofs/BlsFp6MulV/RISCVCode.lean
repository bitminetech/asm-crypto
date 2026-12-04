import Models.BlsFp6MulVImage
import Proofs.BlsFp12Conjugate.RISCVCode

namespace Crypto.BlsFp6MulV.RISCV64

open Crypto.AES128CTR.RISCV64 (Op decodeChunk)
open Crypto.Poly1305.RISCV64 (callerEnter callerLeave scalar)
open Crypto.BlsFp12Conjugate.RISCV64 (copyLoop)

def prepare : List Op := (callerEnter 96 ++
  [scalar (.add 9 0 10) 2, scalar (.add 18 0 11) 2, scalar (.add 10 0 2) 2,
   scalar (.addi 11 18 192) 4]).map .core

def call : Op := .core (.core (.core (.jal 1#5 (BitVec.ofInt 64 (riscvCalleeDelta - riscvCallOffset)))))

def highArgs : List Op :=
  [scalar (.addi 29 18 96) 4, scalar (.addi 30 9 192) 4, scalar (.addi 7 0 12) 2].map .core
def middleArgs : List Op :=
  [scalar (.add 29 0 18) 2, scalar (.addi 30 9 96) 4, scalar (.addi 7 0 12) 2].map .core
def lowArgs : List Op :=
  [scalar (.add 29 0 2) 2, scalar (.add 30 0 9) 2, scalar (.addi 7 0 12) 2].map .core

def code : List Op :=
  prepare ++ [call] ++ highArgs ++ copyLoop ++ middleArgs ++ copyLoop ++ lowArgs ++ copyLoop ++ (callerLeave 96).map .core

set_option maxRecDepth 12000 in
theorem exact_code : riscvInstructions.mapM decodeChunk = some code := by decide +kernel

end Crypto.BlsFp6MulV.RISCV64
