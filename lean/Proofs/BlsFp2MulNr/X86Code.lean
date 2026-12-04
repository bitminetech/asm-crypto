import Models.BlsFp2MulNrImage
import Proofs.BlsFp12Conjugate.X86Code
import Proofs.BlsFp2Neg.X86Entry

namespace Crypto.BlsFp2MulNr.X86_64

open X86
open Crypto.BlsFp12Conjugate.X86_64 (copyWord)
open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.BlsFp2Neg.X86_64 (keepPointers)

def beforeSub : List Instr := callerEnter 56#64 4 ++ keepPointers ++
  [⟨.lea .q .rdi (fromReg .rsp 0), 4⟩, ⟨.lea .q .rsi (fromReg .rbp 0), 4⟩,
   ⟨.lea .q .rdx (fromReg .rbp 48), 4⟩]

def subtractCall : Instr := ⟨.call (.rel (BitVec.ofInt 64 (x86SubDelta - x86SubCallOffset - 5))), 5⟩

def beforeAdd : List Instr :=
  [⟨.lea .q .rdi (fromReg .rbx 48), 4⟩, ⟨.lea .q .rsi (fromReg .rbp 0), 4⟩,
   ⟨.lea .q .rdx (fromReg .rbp 48), 4⟩]

def additionCall : Instr := ⟨.call (.rel (BitVec.ofInt 64 (x86AddDelta - x86AddCallOffset - 5))), 5⟩

def copyStart : List Instr :=
  [⟨.lea .q .rcx (fromReg .rsp 0), 4⟩, ⟨.lea .q .rdx (fromReg .rbx 0), 3⟩]
def copy : List Instr := (List.replicate 6 copyWord).flatten

def code : List Instr :=
  beforeSub ++ [subtractCall] ++ beforeAdd ++ [additionCall] ++ copyStart ++ copy ++ returnCode 56#64 4

theorem exact_code :
    x86Instructions.mapM Crypto.AES128CTR.X86_64.decodeChunk = some code := by decide +kernel

end Crypto.BlsFp2MulNr.X86_64
