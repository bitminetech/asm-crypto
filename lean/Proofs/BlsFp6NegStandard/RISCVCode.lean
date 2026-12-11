import Models.BlsFp6NegStandardImage
import Proofs.BlsFp2NegStandard.RISCVCode

namespace Crypto.BlsFp6NegStandard.RISCV64

open Crypto.AES128CTR (checkedRoutine)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk flow)
open Crypto.Poly1305.RISCV64 (callerLeave scalar)

def args (lane : Fin 3) : List Crypto.Poly1305.RISCV64.Op :=
  if lane.val = 0 then Crypto.BlsFp2NegStandard.RISCV64.args false
  else
    let offset := BitVec.ofNat 64 (96 * lane.val)
    [scalar (.addi 10 9 offset) 4, scalar (.addi 11 18 offset) 4]

def callOffset (lane : Fin 3) : Nat := 36 + 12 * lane.val

def callInstruction (lane : Fin 3) : Op :=
  .core (.core (.core (.jal 1#5 (BitVec.ofInt 64 (riscvReferenceDelta - (callOffset lane : Int))))))

abbrev enter := Crypto.BlsFp2NegStandard.RISCV64.enter

def code : List Op :=
  enter ++ [callInstruction 0] ++ (args 1).map .core ++ [callInstruction 1] ++
    (args 2).map .core ++ [callInstruction 2] ++ (callerLeave 0).map .core

set_option maxRecDepth 8192 in
theorem exact_code : riscvInstructions.mapM decodeChunk = some code := by decide +kernel

set_option maxRecDepth 8192 in
theorem exact_calls :
    checkedRoutine decodeChunk Op.width flow (-riscvReferenceDelta).toNat
      riscvInstructions [(36, 0), (48, 0), (60, 0)] 92 = true := by decide +kernel

end Crypto.BlsFp6NegStandard.RISCV64
