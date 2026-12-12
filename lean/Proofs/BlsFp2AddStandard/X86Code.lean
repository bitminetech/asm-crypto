import Models.BlsFp2AddStandardImage
import Proofs.BlsFp2Add.X86Entry
import Proofs.BlsFpAdd.X86StandardAmbient

namespace Crypto.BlsFp2AddStandard.X86_64

open X86
open Crypto.AES128CTR (checkedRoutine)
open Crypto.AES128CTR.X86_64 (decodeChunk flow)
open Crypto.BlsFp2Add.X86_64 (keepPointers args)

def enter : List Instr :=
  [⟨.push .q (.reg .rbx), 1⟩, ⟨.push .q (.reg .rbp), 1⟩, ⟨.push .q (.reg .r12), 2⟩] ++
    keepPointers

def leave : List Instr :=
  [⟨.pop .q (.reg .r12), 2⟩, ⟨.pop .q (.reg .rbp), 1⟩, ⟨.pop .q (.reg .rbx), 1⟩, ⟨.ret, 1⟩]

def bytes (sha : Bool) := if sha then Image.x86ShaInstructions else Image.x86Instructions

def scalarDelta (sha : Bool) := if sha then Image.x86ShaScalarDelta else Image.x86ScalarDelta

def branch (sha : Bool) (off : Nat) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (scalarDelta sha - off - 5))), 5⟩

def code (sha : Bool) : List Instr :=
  enter ++ [branch sha 13] ++ args true ++ [branch sha 31] ++ leave

theorem exact_code (sha : Bool) : (bytes sha).mapM decodeChunk = some (code sha) := by
  cases sha <;> decide +kernel

theorem exact_calls (sha : Bool) :
    checkedRoutine decodeChunk Instr.len flow (-(scalarDelta sha)).toNat
      (bytes sha) [(13, 0), (31, 0)] 40 = true := by
  cases sha <;> decide +kernel

end Crypto.BlsFp2AddStandard.X86_64
