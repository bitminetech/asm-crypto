import Models.BlsFp2MulFpStandardImage
import Proofs.BlsFp2Add.RISCVCode
import Proofs.BlsFpMul.RISCVStandardCode

namespace Crypto.BlsFp2MulFpStandard.RISCV64

open Crypto.AES128CTR (checkedRoutine)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk flow)
open Crypto.Poly1305.RISCV64 (scalar)
open Crypto.BlsFp2Add.RISCV64 (keepPointers)

def enter : List Op :=
  ([scalar (.addi 2 2 (-32)) 2,
    scalar (.store .double 1 2 0) 2,
    scalar (.store .double 9 2 8) 2,
    scalar (.store .double 18 2 16) 2,
    scalar (.store .double 19 2 24) 2] ++ keepPointers).map .core

def leave : List Op :=
  [scalar (.load .double 19 2 24) 2,
   scalar (.load .double 18 2 16) 2,
   scalar (.load .double 9 2 8) 2,
   scalar (.load .double 1 2 0) 2,
   scalar (.addi 2 2 32) 2, scalar .ret 2].map .core

def branch (off : Nat) : Op :=
  .core (.core (.core (.jal 1#5 (BitVec.ofInt 64 (Image.riscvMulDelta - off)))))

def upperArgs : List Op :=
  [scalar (.addi 10 9 48) 4, scalar (.add 11 0 18) 2, scalar (.addi 12 19 48) 4].map .core

def code : List Op :=
  enter ++ [branch 16] ++ upperArgs ++ [branch 30] ++ leave

theorem exact_code : Image.riscvInstructions.mapM decodeChunk = some code := by
  decide +kernel

theorem exact_calls :
    checkedRoutine decodeChunk Op.width flow (-Image.riscvMulDelta).toNat
      Image.riscvInstructions [(16, 0), (30, 0)] 44 = true := by
  decide +kernel

end Crypto.BlsFp2MulFpStandard.RISCV64
