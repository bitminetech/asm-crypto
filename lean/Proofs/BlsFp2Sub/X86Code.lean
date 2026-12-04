import Models.BlsFp2SubImage
import Proofs.BlsFp2Add.X86Code

namespace Crypto.BlsFp2Sub.X86_64

open X86
open Crypto.AES128CTR (checkedRoutine)
open Crypto.AES128CTR.X86_64 (decodeChunk flow)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.BlsFp2Add.X86_64 (args callOffset enter)

def callInstruction (upper : Bool) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (x86ReferenceDelta - (callOffset upper : Int) - 5))), 5⟩

def code : List Instr :=
  enter ++ [callInstruction false] ++ args true ++ [callInstruction true] ++ returnCode 8#64 4

set_option maxRecDepth 8192 in
theorem exact_code : x86Instructions.mapM decodeChunk = some code := by decide +kernel

set_option maxRecDepth 8192 in
theorem exact_calls :
    checkedRoutine decodeChunk Instr.len flow (-x86ReferenceDelta).toNat
      x86Instructions [(34, 0), (52, 0)] 71 = true := by decide +kernel

end Crypto.BlsFp2Sub.X86_64
