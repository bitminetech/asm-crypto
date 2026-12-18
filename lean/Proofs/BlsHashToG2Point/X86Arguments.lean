import Proofs.BlsHashToG2Point.X86Code
import Proofs.Poly1305.X86MacFragments
import Proofs.Poly1305.X86AeadCode

set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
namespace Crypto.BlsHashToG2Point.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (leaWord)

inductive CallSite where
  | xmd | field0 | field1 | field2 | field3
  | swu0 | swu1 | iso0 | iso1 | add | clear

def CallSite.offset : CallSite → Nat
  | .xmd => 63
  | .field0 => 79
  | .field1 => 95
  | .field2 => 114
  | .field3 => 133
  | .swu0 => 152
  | .swu1 => 176
  | .iso0 => 200
  | .iso1 => 219
  | .add => 245
  | .clear => 268

def CallSite.start : CallSite → Nat
  | .xmd => 63
  | .field0 => 68
  | .field1 => 84
  | .field2 => 100
  | .field3 => 119
  | .swu0 => 138
  | .swu1 => 162
  | .iso0 => 186
  | .iso1 => 205
  | .add => 224
  | .clear => 250

def CallSite.index : CallSite → Nat
  | .xmd => 17
  | .field0 => 18
  | .field1 => 21
  | .field2 => 24
  | .field3 => 27
  | .swu0 => 30
  | .swu1 => 35
  | .iso0 => 40
  | .iso1 => 43
  | .add => 46
  | .clear => 50

def CallSite.delta (adx : Bool) : CallSite → Int
  | .xmd => if adx then x86ShaXmdDelta else x86XmdDelta
  | .field0 => if adx then x86ShaFieldDelta else x86FieldDelta
  | .field1 => if adx then x86ShaFieldDelta else x86FieldDelta
  | .field2 => if adx then x86ShaFieldDelta else x86FieldDelta
  | .field3 => if adx then x86ShaFieldDelta else x86FieldDelta
  | .swu0 => if adx then x86ShaSwuDelta else x86SwuDelta
  | .swu1 => if adx then x86ShaSwuDelta else x86SwuDelta
  | .iso0 => if adx then x86ShaIsoDelta else x86IsoDelta
  | .iso1 => if adx then x86ShaIsoDelta else x86IsoDelta
  | .add => if adx then x86ShaAddDelta else x86AddDelta
  | .clear => if adx then x86ShaClearDelta else x86ClearDelta

def CallSite.call (site : CallSite) (adx : Bool) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (site.delta adx - site.offset - 5))), 5⟩

def CallSite.arguments (_adx : Bool) : CallSite → List Instr
  | .xmd => []
  | .field0 => [leaWord .rdi .rbx 32 4, leaWord .rsi .rbx 1704 7]
  | .field1 => [leaWord .rdi .rbx 96 4, leaWord .rsi .rbx 1752 7]
  | .field2 => [leaWord .rdi .rbx 160 7, leaWord .rsi .rbx 352 7]
  | .field3 => [leaWord .rdi .rbx 224 7, leaWord .rsi .rbx 400 7]
  | .swu0 => [leaWord .rdi .rbx 448 7, leaWord .rsi .rbx 1704 7]
  | .swu1 => [leaWord .rdi .rbx 640 7, leaWord .rsi .rbx 352 7]
  | .iso0 => [leaWord .rdi .rbx 448 7, leaWord .rsi .rbx 832 7]
  | .iso1 => [leaWord .rdi .rbx 640 7, leaWord .rsi .rbx 1120 7]
  | .add => [leaWord .rdi .rbx 832 7, leaWord .rsi .rbx 1120 7, leaWord .rdx .rbx 448 7]
  | .clear => [leaWord .rdi .rbx 448 7, leaWord .rsi .rbx 1704 7, leaWord .rdx .rbp 0 4]

theorem argument_shapes (adx : Bool) (site : CallSite) :
    ((code adx).drop site.index).take (site.arguments adx).length = site.arguments adx ∧
      (((instructions adx).take site.index).map Array.size).sum = site.start ∧
      (((instructions adx).take (site.index + (site.arguments adx).length)).map Array.size).sum = site.offset := by
  cases adx <;> cases site <;> decide +kernel

def CallSite.first : CallSite → Cpu → Val
  | .xmd => fun s => s.regs.get .rdi
  | .field0 => fun s => s.regs.get .rbx + 32
  | .field1 => fun s => s.regs.get .rbx + 96
  | .field2 => fun s => s.regs.get .rbx + 160
  | .field3 => fun s => s.regs.get .rbx + 224
  | .swu0 => fun s => s.regs.get .rbx + 448
  | .swu1 => fun s => s.regs.get .rbx + 640
  | .iso0 => fun s => s.regs.get .rbx + 448
  | .iso1 => fun s => s.regs.get .rbx + 640
  | .add => fun s => s.regs.get .rbx + 832
  | .clear => fun s => s.regs.get .rbx + 448

def CallSite.second : CallSite → Cpu → Val
  | .xmd => fun s => s.regs.get .rsi
  | .field0 => fun s => s.regs.get .rbx + 1704
  | .field1 => fun s => s.regs.get .rbx + 1752
  | .field2 => fun s => s.regs.get .rbx + 352
  | .field3 => fun s => s.regs.get .rbx + 400
  | .swu0 => fun s => s.regs.get .rbx + 1704
  | .swu1 => fun s => s.regs.get .rbx + 352
  | .iso0 => fun s => s.regs.get .rbx + 832
  | .iso1 => fun s => s.regs.get .rbx + 1120
  | .add => fun s => s.regs.get .rbx + 1120
  | .clear => fun s => s.regs.get .rbx + 1704

def CallSite.third : CallSite → Cpu → Val
  | .xmd => fun s => s.regs.get .rdx
  | .field0 => fun s => s.regs.get .rdx
  | .field1 => fun s => s.regs.get .rdx
  | .field2 => fun s => s.regs.get .rdx
  | .field3 => fun s => s.regs.get .rdx
  | .swu0 => fun s => s.regs.get .rdx
  | .swu1 => fun s => s.regs.get .rdx
  | .iso0 => fun s => s.regs.get .rdx
  | .iso1 => fun s => s.regs.get .rdx
  | .add => fun s => s.regs.get .rbx + 448
  | .clear => fun s => s.regs.get .rbp

structure Prepared (adx : Bool) (site : CallSite) (s t : Cpu) : Prop where
  first : t.regs.get .rdi = site.first s
  second : t.regs.get .rsi = site.second s
  third : t.regs.get .rdx = site.third s
  work : t.regs.get .rbx = s.regs.get .rbx
  point : t.regs.get .rbp = s.regs.get .rbp
  stack : t.regs.get .rsp = s.regs.get .rsp
  memory : t.mem = s.mem
  live : t.ms = none
  pc : t.rip = s.rip + BitVec.ofNat 64 (site.offset - site.start)

theorem prepare_effect (adx : Bool) (site : CallSite) (s : Cpu) (live : s.ms = none) :
    Prepared adx site s (execute (site.arguments adx) s) := by
  cases site <;>
    simp (disch := exact live) only [CallSite.arguments, execute,
      List.foldl_cons, List.foldl_nil, Crypto.Poly1305.X86_64.lea_word_effect] <;>
    constructor <;>
    simp (config := {decide := true}) [CallSite.first, CallSite.second, CallSite.third,
      CallSite.offset, CallSite.start, live, Regs.get_set_ne, Regs.get_set_same,
      BitVec.add_assoc]
#print axioms argument_shapes
#print axioms prepare_effect

end Crypto.BlsHashToG2Point.X86_64
