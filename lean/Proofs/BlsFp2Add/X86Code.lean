import Models.BlsFp2AddImage
import Proofs.AES128CTR.X86Code
import Proofs.Poly1305.X86CallerFrame

namespace Crypto.BlsFp2Add.X86_64

open X86
open Crypto.AES128CTR (checkedRoutine)
open Crypto.AES128CTR.X86_64 (decodeChunk flow)
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.HMACSHA256.X86_64 (returnCode)

def args (upper : Bool) : List Instr :=
  let off : Val := if upper then 48 else 0
  [⟨.lea .q .rdi (fromReg .rbx off), if upper then 4 else 3⟩,
   ⟨.lea .q .rsi (fromReg .rbp off), 4⟩,
   ⟨.lea .q .rdx (fromReg .r12 off), if upper then 5 else 4⟩]

def keepPointers : List Instr :=
  [⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩,
   ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩,
   ⟨.mov .q (.reg .r12) (.reg .rdx), 3⟩]

def callOffset (upper : Bool) : Nat := if upper then 52 else 34

def callInstruction (upper : Bool) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (x86ReferenceDelta - (callOffset upper : Int) - 5))), 5⟩

def enter : List Instr := callerEnter 8#64 4 ++ keepPointers ++ args false

def code : List Instr :=
  enter ++ [callInstruction false] ++ args true ++ [callInstruction true] ++ returnCode 8#64 4

set_option maxRecDepth 8192 in
theorem exact_code : x86Instructions.mapM decodeChunk = some code := by decide +kernel

set_option maxRecDepth 8192 in
theorem exact_calls :
    checkedRoutine decodeChunk Instr.len flow (-x86ReferenceDelta).toNat
      x86Instructions [(34, 0), (52, 0)] 71 = true := by decide +kernel

end Crypto.BlsFp2Add.X86_64
