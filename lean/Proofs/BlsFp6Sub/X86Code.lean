import Models.BlsFp6SubImage
import Proofs.BlsFp2Add.X86Code

namespace Crypto.BlsFp6Sub.X86_64

open X86
open Crypto.AES128CTR (checkedRoutine)
open Crypto.AES128CTR.X86_64 (decodeChunk flow)
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.HMACSHA256.X86_64 (returnCode)

def argOffset (lane : Fin 3) : Val := BitVec.ofNat 64 (96 * lane.val)

def args (lane : Fin 3) : List Instr :=
  let offset := argOffset lane
  let width := if lane.val = 2 then 7 else 4
  [⟨.lea .q .rdi (fromReg .rbx offset), if lane.val = 0 then 3 else width⟩,
   ⟨.lea .q .rsi (fromReg .rbp offset), width⟩,
   ⟨.lea .q .rdx (fromReg .r12 offset), if lane.val = 0 then 4 else width + 1⟩]

def callOffset (lane : Fin 3) : Nat := if lane.val = 0 then 34 else if lane.val = 1 then 52 else 79

def callInstruction (lane : Fin 3) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (x86ReferenceDelta - (callOffset lane : Int) - 5))), 5⟩

def enter : List Instr := callerEnter 8#64 4 ++ Crypto.BlsFp2Add.X86_64.keepPointers ++ args 0

def code : List Instr :=
  enter ++ [callInstruction 0] ++ args 1 ++ [callInstruction 1] ++ args 2 ++ [callInstruction 2] ++ returnCode 8#64 4

set_option maxRecDepth 8192 in
theorem exact_code : x86Instructions.mapM decodeChunk = some code := by decide +kernel

set_option maxRecDepth 8192 in
theorem exact_calls :
    checkedRoutine decodeChunk Instr.len flow (-x86ReferenceDelta).toNat
      x86Instructions [(34, 0), (52, 0), (79, 0)] 98 = true := by decide +kernel

end Crypto.BlsFp6Sub.X86_64
