import Models.BlsFp12ConjugateImage
import Proofs.Poly1305.X86CallerFrame
import Proofs.HMACSHA256.X86Return
import Proofs.AES128CTR.X86Code

namespace Crypto.BlsFp12Conjugate.X86_64

open X86
open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.HMACSHA256.X86_64 (returnCode)

def prepare : List Instr := callerEnter 8#64 4 ++
  [⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩,
   ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩,
   ⟨.lea .q .rcx (fromReg .rbp 0), 4⟩,
   ⟨.lea .q .rdx (fromReg .rbx 0), 3⟩]

def copyWord : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem (fromReg .rcx 0)), 3⟩,
   ⟨.mov .q (.mem (fromReg .rdx 0)) (.reg .rax), 3⟩,
   ⟨.lea .q .rcx (fromReg .rcx 8), 4⟩, ⟨.lea .q .rdx (fromReg .rdx 8), 4⟩]

def copy : List Instr := (List.replicate 36 copyWord).flatten

def highArgs : List Instr :=
  [⟨.lea .q .rdi (fromReg .rbx 288), 7⟩, ⟨.lea .q .rsi (fromReg .rbp 288), 7⟩]

def call : Instr := ⟨.call (.rel (BitVec.ofInt 64 (x86ReferenceDelta - 545 - 5))), 5⟩
def code : List Instr := prepare ++ copy ++ highArgs ++ [call] ++ returnCode 8#64 4

set_option maxRecDepth 12000 in
theorem exact_code :
    x86Instructions.mapM Crypto.AES128CTR.X86_64.decodeChunk = some code := by decide +kernel

end Crypto.BlsFp12Conjugate.X86_64
