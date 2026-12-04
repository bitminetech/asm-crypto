import Models.BlsFp2AddImage
import Proofs.AES128CTR.RISCV64Code
import Proofs.Poly1305.RISCV64CallerFrame

namespace Crypto.BlsFp2Add.RISCV64

open Crypto.AES128CTR (checkedRoutine)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk flow)
open Crypto.Poly1305.RISCV64 (callerEnter callerLeave scalar)

def args (upper : Bool) : List Crypto.Poly1305.RISCV64.Op :=
  if upper then
    [scalar (.addi 10 9 48) 4, scalar (.addi 11 18 48) 4, scalar (.addi 12 19 48) 4]
  else
    [scalar (.add 10 0 9) 2, scalar (.add 11 0 18) 2, scalar (.add 12 0 19) 2]

def keepPointers : List Crypto.Poly1305.RISCV64.Op :=
  [scalar (.add 9 0 10) 2, scalar (.add 18 0 11) 2, scalar (.add 19 0 12) 2]

def callOffset (upper : Bool) : Nat := if upper then 56 else 40

def callInstruction (upper : Bool) : Op :=
  .core (.core (.core (.jal 1#5 (BitVec.ofInt 64 (riscvReferenceDelta - (callOffset upper : Int))))))

def enter : List Op := (callerEnter 0 ++ keepPointers ++ args false).map .core

def code : List Op :=
  enter ++ [callInstruction false] ++ (args true).map .core ++ [callInstruction true] ++ (callerLeave 0).map .core

set_option maxRecDepth 8192 in
theorem exact_code : riscvInstructions.mapM decodeChunk = some code := by decide +kernel

set_option maxRecDepth 8192 in
theorem exact_calls :
    checkedRoutine decodeChunk Op.width flow (-riscvReferenceDelta).toNat
      riscvInstructions [(40, 0), (56, 0)] 88 = true := by decide +kernel

end Crypto.BlsFp2Add.RISCV64
