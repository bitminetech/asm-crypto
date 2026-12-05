import Models.BlsFp2MulImage
import Proofs.BlsFp12Conjugate.X86Code
import Proofs.BlsFp2Neg.X86Entry
import Proofs.BlsFpMul.X86Code

namespace Crypto.BlsFp2Mul.X86_64

open X86
open Crypto.BlsFp12Conjugate.X86_64 (copyWord)
open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.BlsFpMul.X86_64 (mov)

def address (dst base : GPR) (delta : Val) (width : Nat) : Instr :=
  ⟨.lea .q dst (fromReg base delta), width⟩

def call (target : Int) (offset : Nat) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (target - offset - 5))), 5⟩

def savePointers : List Instr :=
  callerEnter 200#64 7 ++ [mov .rbx .rdi, mov .rbp .rsi, mov .r12 .rdx]

def firstMulArgs : List Instr :=
  [address .rdi .rsp 0 4, address .rsi .rbp 0 4, address .rdx .r12 0 4]

def secondMulArgs : List Instr :=
  [address .rdi .rsp 48 5, address .rsi .rbp 48 4, address .rdx .r12 48 5]

def leftAddArgs : List Instr :=
  [address .rdi .rsp 96 5, address .rsi .rbp 0 4, address .rdx .rbp 48 4]

def rightAddArgs : List Instr :=
  [address .rdi .rsp 144 8, address .rsi .r12 0 4, address .rdx .r12 48 5]

def crossMulArgs : List Instr :=
  [address .rdi .rsp 96 5, address .rsi .rsp 96 5, address .rdx .rsp 144 8]

def crossSub0Args : List Instr :=
  [address .rdi .rsp 96 5, address .rsi .rsp 96 5, address .rdx .rsp 0 4]

def crossSub1Args : List Instr :=
  [address .rdi .rsp 96 5, address .rsi .rsp 96 5, address .rdx .rsp 48 5]

def realSubArgs : List Instr :=
  [address .rdi .rbx 0 3, address .rsi .rsp 0 4, address .rdx .rsp 48 5]

def outputCopy : List Instr :=
  [address .rcx .rsp 96 5, address .rdx .rbx 48 4] ++ (List.replicate 6 copyWord).flatten

def code : List Instr :=
  savePointers ++ firstMulArgs ++ [call x86MulDelta 38] ++ secondMulArgs ++ [call x86MulDelta 57] ++
  leftAddArgs ++ [call x86AddDelta 75] ++ rightAddArgs ++ [call x86AddDelta 97] ++
  crossMulArgs ++ [call x86MulDelta 120] ++ crossSub0Args ++ [call x86SubDelta 139] ++
  crossSub1Args ++ [call x86SubDelta 159] ++ realSubArgs ++ [call x86SubDelta 176] ++
  outputCopy ++ returnCode 200#64 7

set_option maxRecDepth 13000 in
theorem exact_code : x86Instructions.mapM Crypto.AES128CTR.X86_64.decodeChunk = some code := by
  decide +kernel

end Crypto.BlsFp2Mul.X86_64
