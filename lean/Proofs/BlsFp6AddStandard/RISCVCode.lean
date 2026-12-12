import Models.BlsFp6AddStandardImage
import Proofs.BlsFp2AddStandard.RISCVCode
import Proofs.BlsFpAdd.RISCVStandardCode

namespace Crypto.BlsFp6AddStandard.RISCV64

open Crypto.AES128CTR (checkedRoutine)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk flow)
open Crypto.Poly1305.RISCV64 (scalar)
open Crypto.BlsFp2AddStandard.RISCV64 (enter leave)

def args (off : BitVec 64) : List Op :=
  [scalar (.addi 10 9 off) 4, scalar (.addi 11 18 off) 4,
    scalar (.addi 12 19 off) 4].map .core

def branch (off : Nat) : Op :=
  .core (.core (.core (.jal 1#5 (BitVec.ofInt 64 (Image.riscvChildDelta - off)))))

def code : List Op :=
  enter ++ [branch 16] ++ args 96 ++ [branch 32] ++ args 192 ++ [branch 48] ++ leave

theorem exact_code : Image.riscvInstructions.mapM decodeChunk = some code := by
  decide +kernel

theorem exact_calls :
    checkedRoutine decodeChunk Op.width flow (-Image.riscvChildDelta).toNat
      Image.riscvInstructions [(16, 0), (32, 0), (48, 0)] 62 = true := by
  decide +kernel

end Crypto.BlsFp6AddStandard.RISCV64
