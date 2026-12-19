import Proofs.BlsSign.X86Capture
import Proofs.Poly1305.X86MacFragments
import Proofs.Poly1305.X86AeadCode

set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
namespace Crypto.BlsSign.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (leaWord move move_effect)

inductive CallSite where
  | secret | point | mul | compress

def CallSite.offset : CallSite → Nat
  | .secret => 33
  | .point => 84
  | .mul => 108
  | .compress => 124

def CallSite.start : CallSite → Nat
  | .secret => 26
  | .point => 59
  | .mul => 94
  | .compress => 113

def CallSite.index : CallSite → Nat
  | .secret => 11
  | .point => 20
  | .mul => 28
  | .compress => 32

def CallSite.delta (adx : Bool) : CallSite → Int
  | .secret => if adx then x86ShaSecretDelta else x86SecretDelta
  | .point => if adx then x86ShaPointDelta else x86PointDelta
  | .mul => if adx then x86ShaMulDelta else x86MulDelta
  | .compress => if adx then x86ShaCompressDelta else x86CompressDelta

def CallSite.call (site : CallSite) (adx : Bool) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (site.delta adx - site.offset - 5))), 5⟩

def CallSite.arguments (_adx : Bool) : CallSite → List Instr
  | .secret => [move .rdi .rbx, leaWord .rsi .rsp 0 4]
  | .point => [leaWord .r14 .r12 8 5, move .rdi .rbp,
      ⟨.lea .q .rsi {ripRel := true, disp := 41094#64}, 7⟩,
      leaWord .rdx .r14 288 7, move .rcx .r14]
  | .mul => [move .rdi .r14, leaWord .rsi .rsp 0 4, leaWord .rdx .r14 288 7]
  | .compress => [leaWord .rdi .r14 288 7, leaWord .rsi .r13 0 4]

theorem argument_shapes (adx : Bool) (site : CallSite) :
    ((code adx).drop site.index).take (site.arguments adx).length = site.arguments adx ∧
      (((instructions adx).take site.index).map Array.size).sum = site.start ∧
      (((instructions adx).take (site.index + (site.arguments adx).length)).map Array.size).sum = site.offset := by
  cases adx <;> cases site <;> decide +kernel

def CallSite.first : CallSite → Cpu → Val
  | .secret => fun s => s.regs.get .rbx
  | .point => fun s => s.regs.get .rbp
  | .mul => fun s => s.regs.get .r14
  | .compress => fun s => s.regs.get .r14 + 288

def CallSite.second : CallSite → Cpu → Val
  | .secret => fun s => s.regs.get .rsp
  | .point => fun s => s.rip + 41109
  | .mul => fun s => s.regs.get .rsp
  | .compress => fun s => s.regs.get .r13

def CallSite.third : CallSite → Cpu → Val
  | .secret => fun s => s.regs.get .rdx
  | .point => fun s => s.regs.get .r12 + 8 + 288
  | .mul => fun s => s.regs.get .r14 + 288
  | .compress => fun s => s.regs.get .rdx

def CallSite.fourth : CallSite → Cpu → Val
  | .secret => fun s => s.regs.get .rcx
  | .point => fun s => s.regs.get .r12 + 8
  | .mul => fun s => s.regs.get .rcx
  | .compress => fun s => s.regs.get .rcx

def CallSite.slot : CallSite → Cpu → Val
  | .secret => fun s => s.regs.get .r14
  | .point => fun s => s.regs.get .r12 + 8
  | .mul => fun s => s.regs.get .r14
  | .compress => fun s => s.regs.get .r14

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
    X86.step ⟨.lea .q .rsi {ripRel := true,disp := 41094#64},7⟩ s =
      {s with regs := s.regs.set .rsi (s.rip+41101#64),rip := s.rip+7#64} := by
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

end Crypto.BlsSign.X86_64
