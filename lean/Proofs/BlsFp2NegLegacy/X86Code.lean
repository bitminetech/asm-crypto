import Models.BlsFp2NegLegacyImage
import Proofs.BlsFp2MulNr.X86Code

namespace Crypto.BlsFp2NegLegacy.X86_64

open X86
open Crypto.AES128CTR (checkedRoutine)
open Crypto.AES128CTR.X86_64 (decodeChunk flow)
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.BlsFp2Neg.X86_64 (keepPointers)
open Crypto.BlsFp2MulNr.X86_64 (copy)

def prepare (upper : Bool) : List Instr :=
  let off : Val := if upper then 48 else 0
  [⟨.lea .q .rcx (fromReg .rbp off), 4⟩, ⟨.lea .q .rdx (fromReg .rsp 0), 4⟩] ++ copy ++
  [⟨.lea .q .rdi (fromReg .rsp 0), 4⟩, ⟨.lea .q .rsi (fromReg .rbx off), if upper then 4 else 3⟩]

def call (delta site : Int) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (delta - site - 5))), 5⟩

def code (delta : Int) : List Instr :=
  callerEnter 56#64 4 ++ keepPointers ++ prepare false ++ [call delta 119] ++
  prepare true ++ [call delta 224] ++ returnCode 56#64 4

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

theorem exact_code :
    x86Instructions.mapM decodeChunk = some (code x86ReferenceDelta) ∧
    x86ShaInstructions.mapM decodeChunk = some (code x86ShaReferenceDelta) := by decide +kernel

theorem exact_calls :
    checkedRoutine decodeChunk Instr.len flow 0 x86Instructions
      [(119, x86ReferenceDelta), (224, x86ReferenceDelta)] 243 = true ∧
    checkedRoutine decodeChunk Instr.len flow 0 x86ShaInstructions
      [(119, x86ShaReferenceDelta), (224, x86ShaReferenceDelta)] 243 = true := by decide +kernel

#print axioms exact_code
#print axioms exact_calls

end Crypto.BlsFp2NegLegacy.X86_64
