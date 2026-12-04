import Models.BlsFp2SubImage
import Proofs.BlsFp2Add.RISCVCode

namespace Crypto.BlsFp2Sub.RISCV64

open Crypto.AES128CTR (checkedRoutine)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk flow)
open Crypto.BlsFp2Add.RISCV64 (args callOffset enter)
open Crypto.Poly1305.RISCV64 (callerLeave)

def callInstruction (upper : Bool) : Op :=
  .core (.core (.core (.jal 1#5 (BitVec.ofInt 64 (riscvReferenceDelta - (callOffset upper : Int))))))

def code : List Op :=
  enter ++ [callInstruction false] ++ (args true).map .core ++ [callInstruction true] ++ (callerLeave 0).map .core

set_option maxRecDepth 8192 in
theorem exact_code : riscvInstructions.mapM decodeChunk = some code := by decide +kernel

set_option maxRecDepth 8192 in
theorem exact_calls :
    checkedRoutine decodeChunk Op.width flow (-riscvReferenceDelta).toNat
      riscvInstructions [(40, 0), (56, 0)] 88 = true := by decide +kernel

end Crypto.BlsFp2Sub.RISCV64
