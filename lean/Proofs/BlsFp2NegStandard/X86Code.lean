import Models.BlsFp2NegStandardImage
import Proofs.BlsFp2Add.X86Code

namespace Crypto.BlsFp2NegStandard.X86_64

open X86
open Crypto.AES128CTR (checkedRoutine)
open Crypto.AES128CTR.X86_64 (decodeChunk flow)
open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.HMACSHA256.X86_64 (returnCode)

def args (upper : Bool) : List Instr := (Crypto.BlsFp2Add.X86_64.args upper).take 2

def keepPointers : List Instr := Crypto.BlsFp2Add.X86_64.keepPointers.take 2

def enter : List Instr := callerEnter 8#64 4 ++ keepPointers ++ args false

def callOffset (upper : Bool) : Nat := if upper then 40 else 27

def callInstruction (upper : Bool) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (x86ReferenceDelta - (callOffset upper : Int) - 5))), 5⟩

def code : List Instr :=
  enter ++ [callInstruction false] ++ args true ++ [callInstruction true] ++ returnCode 8#64 4

set_option maxRecDepth 8192 in
theorem exact_code : x86Instructions.mapM decodeChunk = some code := by decide +kernel

set_option maxRecDepth 8192 in
theorem exact_calls :
    checkedRoutine decodeChunk Instr.len flow (-x86ReferenceDelta).toNat
      x86Instructions [(27, 0), (40, 0)] 59 = true := by decide +kernel

end Crypto.BlsFp2NegStandard.X86_64
