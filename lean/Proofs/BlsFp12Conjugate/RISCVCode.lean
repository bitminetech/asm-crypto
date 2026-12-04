import Models.BlsFp12ConjugateImage
import Proofs.Poly1305.RISCV64CallerFrame
import Proofs.AES128CTR.RISCV64Code

namespace Crypto.BlsFp12Conjugate.RISCV64

open Crypto.AES128CTR.RISCV64 (Op decodeChunk)
open Crypto.Poly1305.RISCV64 (callerEnter callerLeave scalar)

def prepare : List Op := (callerEnter 0 ++
  [scalar (.add 9 0 10) 2, scalar (.add 18 0 11) 2,
   scalar (.add 29 0 18) 2, scalar (.add 30 0 9) 2, scalar (.addi 7 0 36) 4]).map .core

def copyLoop : List Op :=
  [scalar (.load .double 28 29 0) 4, scalar (.store .double 28 30 0) 4,
   scalar (.addi 29 29 8) 2, scalar (.addi 30 30 8) 2, scalar (.addi 7 7 (-1#64)) 2,
   scalar (.branch .ne 7 0 (-14#64)) 4].map .core

def highArgs : List Op := [scalar (.addi 10 9 288) 4, scalar (.addi 11 18 288) 4].map .core

def call : Op :=
  .core (.core (.core (.jal 1#5 (BitVec.ofInt 64 (riscvReferenceDelta - 66)))))

def code : List Op := prepare ++ copyLoop ++ highArgs ++ [call] ++ (callerLeave 0).map .core

set_option maxRecDepth 12000 in
theorem exact_code : riscvInstructions.mapM decodeChunk = some code := by decide +kernel

end Crypto.BlsFp12Conjugate.RISCV64
