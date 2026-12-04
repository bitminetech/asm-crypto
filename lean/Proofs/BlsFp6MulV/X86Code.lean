import Models.BlsFp6MulVImage
import Proofs.BlsFp12Conjugate.X86Code
import Proofs.BlsFp2Neg.X86Entry

namespace Crypto.BlsFp6MulV.X86_64

open X86
open Crypto.BlsFp12Conjugate.X86_64 (copyWord)
open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.BlsFp2Neg.X86_64 (keepPointers)

def prepare : List Instr := callerEnter 104#64 4 ++ keepPointers ++
  [⟨.lea .q .rdi (fromReg .rsp 0), 4⟩, ⟨.lea .q .rsi (fromReg .rbp 192), 7⟩]

def call : Instr := ⟨.call (.rel (BitVec.ofInt 64 (x86CalleeDelta - x86CallOffset - 5))), 5⟩

def highArgs : List Instr := [⟨.lea .q .rcx (fromReg .rbp 96), 4⟩, ⟨.lea .q .rdx (fromReg .rbx 192), 7⟩]
def middleArgs : List Instr := [⟨.lea .q .rcx (fromReg .rbp 0), 4⟩, ⟨.lea .q .rdx (fromReg .rbx 96), 4⟩]
def lowArgs : List Instr := [⟨.lea .q .rcx (fromReg .rsp 0), 4⟩, ⟨.lea .q .rdx (fromReg .rbx 0), 3⟩]
def copy : List Instr := (List.replicate 12 copyWord).flatten

def code : List Instr :=
  prepare ++ [call] ++ highArgs ++ copy ++ middleArgs ++ copy ++ lowArgs ++ copy ++ returnCode 104#64 4

set_option maxRecDepth 12000 in
theorem exact_code :
    x86Instructions.mapM Crypto.AES128CTR.X86_64.decodeChunk = some code := by decide +kernel

end Crypto.BlsFp6MulV.X86_64
