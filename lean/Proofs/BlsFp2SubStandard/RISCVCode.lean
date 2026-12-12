import Models.BlsFp2SubStandardImage
import Proofs.BlsFp2Add.RISCVCode
import Proofs.BlsFpSub.RISCVStandardCode

namespace Crypto.BlsFp2SubStandard.RISCV64

open Crypto.AES128CTR (checkedRoutine)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk flow)
open Crypto.Poly1305.RISCV64 (scalar)
open Crypto.BlsFp2Add.RISCV64 (args keepPointers)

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
  .core (.core (.core (.jal 1#5 (BitVec.ofInt 64 (Image.riscvScalarDelta - off)))))

def code : List Op :=
  enter ++ [branch 16] ++ (args true).map .core ++ [branch 32] ++ leave

theorem exact_code : Image.riscvInstructions.mapM decodeChunk = some code := by
  decide +kernel

theorem exact_calls :
    checkedRoutine decodeChunk Op.width flow (-Image.riscvScalarDelta).toNat
      Image.riscvInstructions [(16, 0), (32, 0)] 46 = true := by
  decide +kernel

end Crypto.BlsFp2SubStandard.RISCV64
