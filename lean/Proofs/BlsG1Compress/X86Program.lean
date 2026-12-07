import Proofs.BlsG1Compress.X86Code
import Proofs.Poly1305.X86CallerFrame

namespace Crypto.BlsG1Compress.X86_64

open X86
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.Poly1305.X86_64 (callerEnter loadWord move)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.BlsFp2Sgn0.X86_64 (foldWord)

def capture : List Instr := callerEnter 120#64 4 ++ [move .rbx .rdi, move .rbp .rsi]

def scanInit : List Instr :=
  [⟨.lea .q .rcx (fromReg .rbx 96), 4⟩, ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩]

def scan : List Instr := scanInit ++ (List.replicate 6 foldWord).flatten

def mark : List Instr :=
  [⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩, ⟨.mov .d (.reg .r12) (.imm 128), 6⟩,
   ⟨.mov .d (.reg .rax) (.imm 192), 5⟩, ⟨.cmov .e .q .r12 (.reg .rax), 4⟩]

def head : List Instr := capture ++ scan ++ mark

inductive Callee where
  | affine | toBytes | signBit
  deriving DecidableEq

def Callee.offset : Callee → Nat
  | .affine => 93
  | .toBytes => 106
  | .signBit => 121

def Callee.delta : Callee → Int
  | .affine => x86AffineDelta
  | .toBytes => x86ToBytesDelta
  | .signBit => x86SignBitDelta

def Callee.arguments : Callee → List Instr
  | .affine => [⟨.lea .q .rdi (fromReg .rbx), 3⟩, ⟨.lea .q .rsi (fromReg .rsp), 4⟩]
  | .toBytes => [⟨.lea .q .rdi (fromReg .rbp), 4⟩, ⟨.lea .q .rsi (fromReg .rsp), 4⟩]
  | .signBit => [⟨.lea .q .rdi (fromReg .rsp 96), 5⟩, ⟨.lea .q .rsi (fromReg .rsp 48), 5⟩]

def Callee.call (r : Callee) : Instr := ⟨.call (.rel (BitVec.ofInt 64 (r.delta - r.offset - 5))), 5⟩

def Callee.segment (r : Callee) : List Instr := r.arguments ++ [r.call]

def emit : List Instr :=
  [loadWord .rax .rsp 96 5,
   ⟨.shift .shl .d (.reg .rax) (.imm8 5), 3⟩,
   ⟨.bin .or .d (.reg .rax) (.reg .r12), 3⟩,
   ⟨.bin .or .b (.mem (fromReg .rbp)) (.reg .rax), 3⟩]

def finish : List Instr := ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ :: returnCode 120#64 4

def program : List Instr := head ++ Callee.affine.segment ++ Callee.toBytes.segment ++ Callee.signBit.segment ++ emit ++ finish

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6500000 in
theorem exact_program : x86Instructions.mapM decodeChunk = some program := by decide +kernel

set_option maxRecDepth 20000 in
theorem dispatch_offsets :
    (head.map Instr.len).sum = 86 ∧ (Callee.affine.segment.map Instr.len).sum = 12 ∧
      (Callee.toBytes.segment.map Instr.len).sum = 13 ∧ (Callee.signBit.segment.map Instr.len).sum = 15 ∧
      (emit.map Instr.len).sum = 14 := by decide +kernel

end Crypto.BlsG1Compress.X86_64
