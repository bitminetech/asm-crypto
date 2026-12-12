import Models.KzgBitReversalImage
import Proofs.X25519Add.Decode
import Proofs.Poly1305.X86MacFragments
import Proofs.Poly1305.X86AeadCode

namespace Crypto.KzgBitReversal.X86_64

open X86
open Crypto.X86_64 (ByteReader byte fields)
open Crypto.Poly1305.X86_64 (loadWord saveWord)
open Crypto.ChaCha20.X86_64 (returnInstr)

private def extra (bytes : Array UInt8) : ByteReader Op := do
  let rex ← byte bytes
  guard (0x48 ≤ rex ∧ rex ≤ 0x4f)
  let opcode ← byte bytes
  match opcode with
  | 0x85 =>
    let regs ← fields bytes (rex - 0x40)
    return .bin .test .q regs.rm (.reg regs.r)
  | 0x0f =>
    guard ((← byte bytes) = 0xbd)
    let regs ← fields bytes (rex - 0x40)
    return .bitcnt .bsr .q regs.r regs.rm
  | _ => failure

def decodeChunk (bytes : Array UInt8) : Option Instr := do
  if let some instruction := Crypto.X25519.Add.X86_64.decodeChunk bytes then return instruction
  let (op, width) ← (extra bytes).run 0
  return ⟨op, width⟩

def saved : List (GPR × Nat) :=
  [(.rbx, 1), (.rbp, 1), (.r12, 2), (.r13, 2), (.r14, 2), (.r15, 2)]

def move (dst src : GPR) : Instr := ⟨.mov .q (.reg dst) (.reg src), 3⟩
def clear (dst : GPR) : Instr := ⟨.bin .xor .d (.reg dst) (.reg dst), 3⟩
def test (r : GPR) : Instr := ⟨.bin .test .q (.reg r) (.reg r), 3⟩
def compare (a b : GPR) : Instr := ⟨.bin .cmp .q (.reg a) (.reg b), 3⟩
def immediate (op : BinKind) (r : GPR) (i : Val) : Instr := ⟨.bin op .q (.reg r) (.imm i), 4⟩
def multiply (dst src : GPR) : Instr := ⟨.imulr .q dst (.reg src) none, 4⟩
def add (dst src : GPR) : Instr := ⟨.bin .add .q (.reg dst) (.reg src), 3⟩

def entry : List Instr := (saved.map fun (r, width) => ⟨.push .q (.reg r), width⟩) ++
  [immediate .sub .rsp 8, test .rdx, ⟨.jcc .e 110, 2⟩]

def setup : List Instr :=
  [move .rbx .rdi, move .rbp .rsi, move .r12 .rdx, ⟨.bitcnt .bsr .q .r13 (.reg .rbp), 4⟩, clear .r14]

def setupReverse : List Instr := [move .rax .r14, clear .r15, move .rcx .r13]

def reverseStep : List Instr :=
  [test .rcx, ⟨.jcc .e 18, 2⟩, ⟨.mov .d (.reg .rdx) (.reg .rax), 2⟩,
   ⟨.bin .and .d (.reg .rdx) (.imm 1), 3⟩,
   ⟨.lea .q .r15 {base := some .rdx, index := some .r15, scale := .s2}, 4⟩,
   ⟨.shift .shr .q (.reg .rax) (.imm8 1), 3⟩, immediate .sub .rcx 1,
   ⟨.jmp (.rel (-23#64)), 2⟩]

def paired : List Instr := [compare .r14 .r15, ⟨.jcc .ae 49, 2⟩]

def addresses : List Instr :=
  [move .rsi .r14, multiply .rsi .r12, add .rsi .rbx,
   move .rdi .r15, multiply .rdi .r12, add .rdi .rbx, move .rcx .r12]

def exchange : List Instr :=
  [loadWord .rax .rsi 0 3, loadWord .rdx .rdi 0 3,
   saveWord .rsi 0 .rdx 3, saveWord .rdi 0 .rax 3,
   immediate .add .rsi 8, immediate .add .rdi 8, immediate .sub .rcx 8, ⟨.jcc .ne (-26#64), 2⟩]

def advance : List Instr := [⟨.un .inc .q (.reg .r14), 3⟩, compare .r14 .rbp, ⟨.jcc .b (-94#64), 2⟩]

def prepareInputs : List Instr := [loadWord .rsi .rsi 0 3, loadWord .rdx .rdx 0 3]

def clearStatus : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩

def exit : List Instr := [clearStatus, immediate .add .rsp 8] ++
  (saved.reverse.map fun (r, width) => ⟨.pop .q (.reg r), width⟩) ++ [returnInstr]

def program : List Instr :=
  prepareInputs ++ entry ++ setup ++ setupReverse ++ reverseStep ++ paired ++ addresses ++ exchange ++ advance ++ exit

set_option maxRecDepth 8192 in
theorem exact_program : x86Instructions.mapM decodeChunk = some program := by decide +kernel

end Crypto.KzgBitReversal.X86_64
