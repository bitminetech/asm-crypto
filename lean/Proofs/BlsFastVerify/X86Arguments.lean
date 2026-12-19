import Proofs.BlsFastVerify.X86Capture
import Proofs.Poly1305.X86MacFragments
import Proofs.Poly1305.X86AeadCode

set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
namespace Crypto.BlsFastVerify.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (leaWord move move_effect)

open Crypto.BlsFastVerify.Image

inductive CallSite where
  | aggregate | compress | core

def CallSite.offset : CallSite → Nat
  | .aggregate => 48
  | .compress => 68
  | .core => 92

def CallSite.start : CallSite → Nat
  | .aggregate => 39
  | .compress => 58
  | .core => 73

def CallSite.index : CallSite → Nat
  | .aggregate => 13
  | .compress => 19
  | .core => 22

def CallSite.delta (_adx : Bool) : CallSite → Int
  | .aggregate => x86AggregateDelta
  | .compress => x86CompressDelta
  | .core => x86CoreDelta

def CallSite.call (site : CallSite) (adx : Bool) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (site.delta adx - site.offset - 5))), 5⟩

def CallSite.arguments (_adx : Bool) : CallSite → List Instr
  | .aggregate => [move .r15 .rsp, move .rdi .rbx, leaWord .rsi .r15 0 3]
  | .compress => [leaWord .rdi .r15 0 3, leaWord .rsi .r15 144 7]
  | .core => [leaWord .rdi .r15 144 7, move .rsi .rbp, move .rdx .r12, move .rcx .r13, move .r8 .r14]

theorem argument_shapes (adx : Bool) (site : CallSite) :
    (code.drop site.index).take (site.arguments adx).length = site.arguments adx ∧
      (((bytes adx).take site.index).map Array.size).sum = site.start ∧
      (((bytes adx).take (site.index + (site.arguments adx).length)).map Array.size).sum = site.offset := by
  cases adx <;> cases site <;> decide +kernel

def CallSite.first : CallSite → Cpu → Val
  | .aggregate => fun s => s.regs.get .rbx
  | .compress => fun s => s.regs.get .r15
  | .core => fun s => s.regs.get .r15 + 144#64

def CallSite.second : CallSite → Cpu → Val
  | .aggregate => fun s => s.regs.get .rsp
  | .compress => fun s => s.regs.get .r15 + 144#64
  | .core => fun s => s.regs.get .rbp

def CallSite.third : CallSite → Cpu → Val
  | .aggregate => fun s => s.regs.get .rdx
  | .compress => fun s => s.regs.get .rdx
  | .core => fun s => s.regs.get .r12

def CallSite.fourth : CallSite → Cpu → Val
  | .aggregate => fun s => s.regs.get .rcx
  | .compress => fun s => s.regs.get .rcx
  | .core => fun s => s.regs.get .r13

def CallSite.fifth : CallSite → Cpu → Val
  | .aggregate => fun s => s.regs.get .r8
  | .compress => fun s => s.regs.get .r8
  | .core => fun s => s.regs.get .r14

def CallSite.temp : CallSite → Cpu → Val
  | .aggregate => fun s => s.regs.get .rsp
  | .compress => fun s => s.regs.get .r15
  | .core => fun s => s.regs.get .r15

def CallSite.slot (_site : CallSite) (s : Cpu) : Val := s.regs.get .r14

structure Prepared (adx : Bool) (site : CallSite) (s t : Cpu) : Prop where
  first : t.regs.get .rdi = site.first s
  second : t.regs.get .rsi = site.second s
  third : t.regs.get .rdx = site.third s
  fourth : t.regs.get .rcx = site.fourth s
  fifth : t.regs.get .r8 = site.fifth s
  temp : t.regs.get .r15 = site.temp s
  slot : t.regs.get .r14 = site.slot s
  point : t.regs.get .r13 = s.regs.get .r13
  stack : t.regs.get .rsp = s.regs.get .rsp
  memory : t.mem = s.mem
  live : t.ms = none
  pc : t.rip = s.rip + BitVec.ofNat 64 (site.offset - site.start)

theorem prepare_effect (adx : Bool) (site : CallSite) (s : Cpu) (live : s.ms = none) :
    Prepared adx site s (execute (site.arguments adx) s) := by
  cases site <;>
    simp (disch := exact live) only [CallSite.arguments, execute,
      List.foldl_cons, List.foldl_nil, Crypto.Poly1305.X86_64.lea_word_effect, move_effect] <;>
    constructor <;>
    simp (config := {decide := true}) [CallSite.first, CallSite.second, CallSite.third,
      CallSite.fourth, CallSite.fifth, CallSite.temp, CallSite.slot,
      CallSite.offset, CallSite.start, live, Regs.get_set_ne, Regs.get_set_same,
      BitVec.add_assoc]
#print axioms argument_shapes
#print axioms prepare_effect

end Crypto.BlsFastVerify.X86_64
