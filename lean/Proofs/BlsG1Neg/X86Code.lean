import Models.BlsG1NegImage
import Proofs.X25519Add.Decode
import Proofs.HMACSHA256.X86Frame
import Proofs.HMACSHA256.X86Return
import Proofs.Poly1305.X86AeadCode

namespace Crypto.BlsG1Neg.X86_64

open X86
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.Poly1305.X86_64 (loadWord saveWord)
open Crypto.HMACSHA256.X86_64 (saveCode returnCode)

def move (dst src : GPR) : Instr := ⟨.mov .q (.reg dst) (.reg src), 3⟩
def address (dst src : GPR) (disp : Val) (width : Nat) : Instr := ⟨.lea .q dst (fromReg src disp), width⟩

def copyWord : List Instr :=
  [loadWord .rax .rcx 0 3, saveWord .rdx 0 .rax 3, address .rcx .rcx 8 4, address .rdx .rdx 8 4]

def copyCoordinate (off : Val) (width : Nat) : List Instr :=
  [address .rcx .rbx off width, address .rdx .rbp off 4] ++
    (List.replicate 6 copyWord).flatten

def entry : List Instr := saveCode .key ++ [move .rbx .rdi, move .rbp .rsi]
def arguments : List Instr := [address .rdi .rbp 48 4, address .rsi .rbx 48 4]
def call : Instr := ⟨.call (.rel (BitVec.ofInt 64 (x86FpNegDelta - (x86CallOffset + 5)))), 5⟩
def beforeCall : List Instr := entry ++ copyCoordinate 0 3 ++ copyCoordinate 96 4 ++ arguments
def afterCall : List Instr := ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ :: returnCode 8 4
def program : List Instr := beforeCall ++ [call] ++ afterCall

theorem call_offset : (beforeCall.map Instr.len).sum = x86CallOffset := by decide +kernel

set_option maxRecDepth 8192 in
theorem exact_program : x86Instructions.mapM Crypto.X25519.Add.X86_64.decodeChunk = some program := by
  decide +kernel

end Crypto.BlsG1Neg.X86_64
