import Proofs.BlsCoreVerify.X86Capture
import Proofs.Poly1305.X86MacFragments
import Proofs.Poly1305.X86AeadCode

set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
namespace Crypto.BlsCoreVerify.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (leaWord move move_effect)

open Crypto.BlsCoreVerify.Image

inductive CallSite where
  | parse | group | validate | negate | hash | pair

def CallSite.offset : CallSite → Nat
  | .parse => 46
  | .group => 71
  | .validate => 97
  | .negate => 125
  | .hash => 154
  | .pair => 428

def CallSite.start : CallSite → Nat
  | .parse => 36
  | .group => 60
  | .validate => 87
  | .negate => 111
  | .hash => 130
  | .pair => 415

def CallSite.index : CallSite → Nat
  | .parse => 13
  | .group => 18
  | .validate => 23
  | .negate => 28
  | .hash => 31
  | .pair => 104

def CallSite.delta (_adx : Bool) : CallSite → Int
  | .parse => x86UncompressDelta
  | .group => x86SubgroupDelta
  | .validate => x86ValidateDelta
  | .negate => x86NegDelta
  | .hash => x86HashDelta
  | .pair => x86PairingDelta

def CallSite.call (site : CallSite) (adx : Bool) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (site.delta adx - site.offset - 5))), 5⟩

def CallSite.arguments (_adx : Bool) : CallSite → List Instr
  | .parse => [move .rdi .r12, leaWord .rsi .r13 152 7]
  | .group => [leaWord .rdi .r13 152 7, leaWord .rsi .rsp 0 4]
  | .validate => [move .rdi .rbx, leaWord .rsi .r13 584 7]
  | .negate => [leaWord .rdi .r13 584 7, leaWord .rsi .r13 440 7]
  | .hash => [move .rdi .rbp, ⟨.lea .q .rsi {ripRel := true, disp := 25684#64}, 7⟩,
      leaWord .rdx .r13 880 7, leaWord .rcx .r13 584 7]
  | .pair => [move .rdi .r13, leaWord .rsi .r13 880 7, move .rdx .r14]

theorem argument_shapes (adx : Bool) (site : CallSite) :
    (code.drop site.index).take (site.arguments adx).length = site.arguments adx ∧
      (((bytes adx).take site.index).map Array.size).sum = site.start ∧
      (((bytes adx).take (site.index + (site.arguments adx).length)).map Array.size).sum = site.offset := by
  cases adx <;> cases site <;> decide +kernel

def CallSite.first : CallSite → Cpu → Val
  | .parse => fun s => s.regs.get .r12
  | .group => fun s => s.regs.get .r13 + 152
  | .validate => fun s => s.regs.get .rbx
  | .negate => fun s => s.regs.get .r13 + 584
  | .hash => fun s => s.regs.get .rbp
  | .pair => fun s => s.regs.get .r13

def CallSite.second : CallSite → Cpu → Val
  | .parse => fun s => s.regs.get .r13 + 152
  | .group => fun s => s.regs.get .rsp
  | .validate => fun s => s.regs.get .r13 + 584
  | .negate => fun s => s.regs.get .r13 + 440
  | .hash => fun s => s.rip + 25694
  | .pair => fun s => s.regs.get .r13 + 880

def CallSite.third : CallSite → Cpu → Val
  | .parse => fun s => s.regs.get .rdx
  | .group => fun s => s.regs.get .rdx
  | .validate => fun s => s.regs.get .rdx
  | .negate => fun s => s.regs.get .rdx
  | .hash => fun s => s.regs.get .r13 + 880
  | .pair => fun s => s.regs.get .r14

def CallSite.fourth : CallSite → Cpu → Val
  | .parse => fun s => s.regs.get .rcx
  | .group => fun s => s.regs.get .rcx
  | .validate => fun s => s.regs.get .rcx
  | .negate => fun s => s.regs.get .rcx
  | .hash => fun s => s.regs.get .r13 + 584
  | .pair => fun s => s.regs.get .rcx

def CallSite.slot (_site : CallSite) (s : Cpu) : Val := s.regs.get .r14

structure Prepared (adx : Bool) (site : CallSite) (s t : Cpu) : Prop where
  first : t.regs.get .rdi = site.first s
  second : t.regs.get .rsi = site.second s
  third : t.regs.get .rdx = site.third s
  fourth : t.regs.get .rcx = site.fourth s
  slot : t.regs.get .r14 = site.slot s
  point : t.regs.get .r13 = s.regs.get .r13
  stack : t.regs.get .rsp = s.regs.get .rsp
  memory : t.mem = s.mem
  live : t.ms = none
  pc : t.rip = s.rip + BitVec.ofNat 64 (site.offset - site.start)

theorem literal_lea (s : Cpu) (live : s.ms = none) :
    X86.step ⟨.lea .q .rsi {ripRel := true,disp := 25684#64},7⟩ s =
      {s with regs := s.regs.set .rsi (s.rip+25691#64),rip := s.rip+7#64} := by
  simp [X86.step,Cpu.stopped,live,Ea.offset,Cpu.setReg,Cpu.setRip,Value.writeView,BitVec.add_assoc]

theorem prepare_effect (adx : Bool) (site : CallSite) (s : Cpu) (live : s.ms = none) :
    Prepared adx site s (execute (site.arguments adx) s) := by
  cases site <;>
    simp (disch := exact live) only [CallSite.arguments, execute,
      List.foldl_cons, List.foldl_nil, Crypto.Poly1305.X86_64.lea_word_effect, move_effect, literal_lea] <;>
    constructor <;>
    simp (config := {decide := true}) [CallSite.first, CallSite.second, CallSite.third,
      CallSite.fourth, CallSite.slot,
      CallSite.offset, CallSite.start, live, Regs.get_set_ne, Regs.get_set_same,
      BitVec.add_assoc]
#print axioms argument_shapes
#print axioms literal_lea
#print axioms prepare_effect

end Crypto.BlsCoreVerify.X86_64
