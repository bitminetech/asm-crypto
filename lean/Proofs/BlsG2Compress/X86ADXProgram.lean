import Proofs.BlsG2Compress.X86ADXCode
import Proofs.Poly1305.X86CallerFrame

namespace Crypto.BlsG2Compress.X86_64.ADX

open X86
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.Poly1305.X86_64 (callerEnter loadWord move)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.BlsFp2Sgn0.X86_64 (foldWord)

def capture : List Instr := callerEnter 216#64 7 ++ [move .rbx .rdi, move .rbp .rsi]

def scanInit : List Instr :=
  [⟨.lea .q .rcx (fromReg .rbx 192), 7⟩, ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩]

def scan : List Instr := scanInit ++ (List.replicate 12 foldWord).flatten

def mark : List Instr :=
  [⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩, ⟨.mov .d (.reg .r12) (.imm 128), 6⟩,
   ⟨.mov .d (.reg .rax) (.imm 192), 5⟩, ⟨.cmov .e .q .r12 (.reg .rax), 4⟩]

def head : List Instr := capture ++ scan ++ mark

inductive Callee where
  | affine | toHigh | toLow | signBit
  deriving DecidableEq

def Callee.offset : Callee → Nat
  | .affine => 141
  | .toHigh => 155
  | .toLow => 168
  | .signBit => 186

def Callee.delta : Callee → Int
  | .affine => x86ShaAffineDelta
  | .toHigh | .toLow => x86ShaToBytesDelta
  | .signBit => x86ShaSignBitDelta

def Callee.arguments : Callee → List Instr
  | .affine => [⟨.lea .q .rdi (fromReg .rbx), 3⟩, ⟨.lea .q .rsi (fromReg .rsp), 4⟩]
  | .toHigh => [⟨.lea .q .rdi (fromReg .rsp 48), 5⟩, ⟨.lea .q .rsi (fromReg .rbp), 4⟩]
  | .toLow => [⟨.lea .q .rdi (fromReg .rsp), 4⟩, ⟨.lea .q .rsi (fromReg .rbp 48), 4⟩]
  | .signBit => [⟨.lea .q .rdi (fromReg .rsp 96), 5⟩, ⟨.lea .q .rsi (fromReg .rsp 192), 8⟩]

def Callee.call (r : Callee) : Instr := ⟨.call (.rel (BitVec.ofInt 64 (r.delta - r.offset - 5))), 5⟩

def Callee.segment (r : Callee) : List Instr := r.arguments ++ [r.call]

def emit : List Instr :=
  [loadWord .rax .rsp 192 8,
   ⟨.shift .shl .d (.reg .rax) (.imm8 5), 3⟩,
   ⟨.bin .or .d (.reg .rax) (.reg .r12), 3⟩,
   ⟨.bin .or .b (.mem (fromReg .rbp)) (.reg .rax), 3⟩]

def finish : List Instr := ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ :: returnCode 216#64 7

def program : List Instr := head ++ Callee.affine.segment ++ Callee.toHigh.segment ++ Callee.toLow.segment ++ Callee.signBit.segment ++ emit ++ finish

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6500000 in
theorem exact_program : x86ShaInstructions.mapM decodeChunk = some program := by decide +kernel

set_option maxRecDepth 20000 in
theorem dispatch_offsets :
    (head.map Instr.len).sum = 134 ∧ (Callee.affine.segment.map Instr.len).sum = 12 ∧
      (Callee.toHigh.segment.map Instr.len).sum = 14 ∧ (Callee.toLow.segment.map Instr.len).sum = 13 ∧
      (Callee.signBit.segment.map Instr.len).sum = 18 ∧ (emit.map Instr.len).sum = 17 := by decide +kernel

end Crypto.BlsG2Compress.X86_64.ADX
