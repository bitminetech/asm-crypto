import Models.BlsFp2NegStandardImage
import Proofs.BlsFp2Add.RISCVCode

namespace Crypto.BlsFp2NegStandard.RISCV64

open Crypto.AES128CTR (checkedRoutine)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk flow)
open Crypto.Poly1305.RISCV64 (callerEnter callerLeave)

def args (upper : Bool) : List Crypto.Poly1305.RISCV64.Op :=
  (Crypto.BlsFp2Add.RISCV64.args upper).take 2

def keepPointers : List Crypto.Poly1305.RISCV64.Op := Crypto.BlsFp2Add.RISCV64.keepPointers.take 2

def enter : List Op := (callerEnter 0 ++ keepPointers ++ args false).map .core

def callOffset (upper : Bool) : Nat := if upper then 48 else 36

def callInstruction (upper : Bool) : Op :=
  .core (.core (.core (.jal 1#5 (BitVec.ofInt 64 (riscvReferenceDelta - (callOffset upper : Int))))))

def code : List Op :=
  enter ++ [callInstruction false] ++ (args true).map .core ++ [callInstruction true] ++ (callerLeave 0).map .core

set_option maxRecDepth 8192 in
theorem exact_code : riscvInstructions.mapM decodeChunk = some code := by decide +kernel

set_option maxRecDepth 8192 in
theorem exact_calls :
    checkedRoutine decodeChunk Op.width flow (-riscvReferenceDelta).toNat
      riscvInstructions [(36, 0), (48, 0)] 80 = true := by decide +kernel

end Crypto.BlsFp2NegStandard.RISCV64
