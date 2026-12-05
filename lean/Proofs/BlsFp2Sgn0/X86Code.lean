import Models.BlsFp2Sgn0Image
import Proofs.BlsFpSignBit.X86Code

namespace Crypto.BlsFp2Sgn0.X86_64

open X86
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.Poly1305.X86_64 (loadWord move saveWord)

def arguments (offset : Val) : List Instr :=
  [⟨.lea .q .rdi (fromReg .rsp), 4⟩, ⟨.lea .q .rsi (fromReg .rbp offset), 4⟩]

def beforeFirst : List Instr :=
  Crypto.BlsFpCanonical.X86_64.prologue ++ [move .rbx .rdi, move .rbp .rsi] ++ arguments 0

def firstCall : Instr := ⟨.call (.rel (BitVec.ofInt 64 (x86CanonicalDelta - 33))), 5⟩
def secondCall : Instr := ⟨.call (.rel (BitVec.ofInt 64 (x86CanonicalDelta - 112))), 5⟩

def foldWord : List Instr :=
  [⟨.bin .or .q (.reg .rax) (.mem (fromReg .rcx)), 3⟩, ⟨.lea .q .rcx (fromReg .rcx 8), 4⟩]

def setZero : Instr := ⟨.setcc .e (.reg .rax), 3⟩
def widenZero : Instr := ⟨.movx .zero .d .b .r13 (.reg .rax), 4⟩

def beforeSecond : List Instr :=
  [loadWord .r12 .rsp 0 4, ⟨.bin .and .d (.reg .r12) (.imm 1), 4⟩,
   ⟨.lea .q .rcx (fromReg .rsp), 4⟩, ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩] ++
  (List.replicate 6 foldWord).flatten ++
  [⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩, setZero, widenZero] ++ arguments 48

def emit : List Instr :=
  [loadWord .rax .rsp 0 4, ⟨.bin .and .q (.reg .rax) (.reg .r13), 3⟩,
   ⟨.bin .or .q (.reg .rax) (.reg .r12), 3⟩, saveWord .rbx 0 .rax 3]

def program := beforeFirst ++ [firstCall] ++ beforeSecond ++ [secondCall] ++ emit ++ returnCode 56 4

def decodeChunk (bytes : Array UInt8) : Option Instr :=
  if bytes = #[0x0f, 0x94, 0xc0] then some setZero
  else if bytes = #[0x44, 0x0f, 0xb6, 0xe8] then some widenZero
  else if bytes = #[0x48, 0x0b, 0x01] then some (foldWord[0]!)
  else Crypto.Kzg.FrMul.X86_64.decodeChunk bytes

set_option maxRecDepth 13000 in
theorem exact_program : x86Instructions.mapM decodeChunk = some program := by decide +kernel

end Crypto.BlsFp2Sgn0.X86_64
