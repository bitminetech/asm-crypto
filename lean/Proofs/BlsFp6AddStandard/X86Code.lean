import Models.BlsFp6AddStandardImage
import Proofs.BlsFp2AddStandard.X86Code
import Proofs.BlsFpAdd.X86StandardAmbient

namespace Crypto.BlsFp6AddStandard.X86_64

open X86
open Crypto.AES128CTR (checkedRoutine)
open Crypto.AES128CTR.X86_64 (decodeChunk flow)
open Crypto.BlsFp2AddStandard.X86_64 (enter leave)
open Crypto.ChaCha20.X86_64 (fromReg)

def args (off : Val) (width : Nat) : List Instr :=
  [⟨.lea .q .rdi (fromReg .rbx off), width⟩,
   ⟨.lea .q .rsi (fromReg .rbp off), width⟩,
   ⟨.lea .q .rdx (fromReg .r12 off), width + 1⟩]

def bytes (sha : Bool) := if sha then Image.x86ShaInstructions else Image.x86Instructions

def childDelta (sha : Bool) := if sha then Image.x86ShaChildDelta else Image.x86ChildDelta

def branch (sha : Bool) (off : Nat) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (childDelta sha - off - 5))), 5⟩

def code (sha : Bool) : List Instr :=
  enter ++ [branch sha 13] ++ args 96 4 ++ [branch sha 31] ++ args 192 7 ++ [branch sha 58] ++ leave

theorem exact_code (sha : Bool) : (bytes sha).mapM decodeChunk = some (code sha) := by
  cases sha <;> decide +kernel

theorem exact_calls (sha : Bool) :
    checkedRoutine decodeChunk Instr.len flow (-(childDelta sha)).toNat
      (bytes sha) [(13, 0), (31, 0), (58, 0)] 67 = true := by
  cases sha <;> decide +kernel

end Crypto.BlsFp6AddStandard.X86_64
