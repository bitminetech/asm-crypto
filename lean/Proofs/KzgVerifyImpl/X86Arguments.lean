import Proofs.KzgVerifyImpl.X86Code
import Proofs.Poly1305.X86MacFragments
import Proofs.Poly1305.X86AeadCode

set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
namespace Crypto.Kzg.VerifyImpl.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (leaWord move move_effect)

open Crypto.KzgVerifyImpl.Image

inductive CallSite where
  | negY | canonY | mulP | addP | negH | negZ | canonZ | mulQ | addQ | pairing
  deriving DecidableEq

def CallSite.offset : CallSite → Nat
  | .negY => 44
  | .canonY => 63
  | .mulP => 325
  | .addP => 345
  | .negH => 828
  | .negZ => 1113
  | .canonZ => 1132
  | .mulQ => 1622
  | .addQ => 1644
  | .pairing => 1670

def CallSite.start : CallSite → Nat
  | .negY => 30
  | .canonY => 49
  | .mulP => 307
  | .addP => 330
  | .negH => 814
  | .negZ => 1099
  | .canonZ => 1118
  | .mulQ => 1601
  | .addQ => 1627
  | .pairing => 1657

def CallSite.index : CallSite → Nat
  | .negY => 11
  | .canonY => 14
  | .mulP => 82
  | .addP => 86
  | .negH => 217
  | .negZ => 294
  | .canonZ => 297
  | .mulQ => 427
  | .addQ => 431
  | .pairing => 436

def CallSite.delta (adx : Bool) : CallSite → Int
  | .negY => x86NegDelta
  | .canonY => x86CanonicalDelta
  | .mulP => x86G1MulDelta
  | .addP => x86G1AddDelta
  | .negH => negDelta adx
  | .negZ => x86NegDelta
  | .canonZ => x86CanonicalDelta
  | .mulQ => x86G2MulDelta
  | .addQ => x86G2AddDelta
  | .pairing => x86PairingDelta

def CallSite.call (site : CallSite) (adx : Bool) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (site.delta adx - site.offset - 5))), 5⟩

def CallSite.arguments (_adx : Bool) : CallSite → List Instr
  | .negY => [leaWord .rdi .rbp 320 7, leaWord .rsi .rbp 1256 7]
  | .canonY => [leaWord .rdi .rbp 1256 7, leaWord .rsi .rbp 352 7]
  | .mulP => [leaWord .rdi .r13 8 4, leaWord .rsi .rbp 352 7, leaWord .rdx .rbp 1256 7]
  | .addP => [leaWord .rdi .rbp 0 4, leaWord .rsi .rbp 1256 7, leaWord .rdx .r13 8 4]
  | .negH => [⟨.lea .q .rdi {ripRel := true,disp := 10675#64},7⟩, leaWord .rsi .r13 248 7]
  | .negZ => [leaWord .rdi .rbp 288 7, leaWord .rsi .rbp 1256 7]
  | .canonZ => [leaWord .rdi .rbp 1256 7, leaWord .rsi .rbp 352 7]
  | .mulQ => [leaWord .rdi .r13 584 7, leaWord .rsi .rbp 352 7, leaWord .rdx .rbp 1256 7]
  | .addQ => [leaWord .rdi .rbx 0 3, leaWord .rsi .rbp 1256 7, leaWord .rdx .r13 584 7]
  | .pairing => [move .rdi .r13, leaWord .rsi .rbp 1256 7, move .rdx .r12]

theorem argument_shapes (adx : Bool) (site : CallSite) :
    ((code adx).drop site.index).take (site.arguments adx).length = site.arguments adx ∧
      (((bytes adx).take site.index).map Array.size).sum = site.start ∧
      (((bytes adx).take (site.index + (site.arguments adx).length)).map Array.size).sum = site.offset := by
  cases adx <;> cases site <;> decide +kernel

def CallSite.first : CallSite → Cpu → Val
  | .negY => fun s => s.regs.get .rbp + 320
  | .canonY => fun s => s.regs.get .rbp + 1256
  | .mulP => fun s => s.regs.get .r13 + 8
  | .addP => fun s => s.regs.get .rbp
  | .negH => fun s => s.rip + 10682
  | .negZ => fun s => s.regs.get .rbp + 288
  | .canonZ => fun s => s.regs.get .rbp + 1256
  | .mulQ => fun s => s.regs.get .r13 + 584
  | .addQ => fun s => s.regs.get .rbx
  | .pairing => fun s => s.regs.get .r13

def CallSite.second : CallSite → Cpu → Val
  | .negY => fun s => s.regs.get .rbp + 1256
  | .canonY => fun s => s.regs.get .rbp + 352
  | .mulP => fun s => s.regs.get .rbp + 352
  | .addP => fun s => s.regs.get .rbp + 1256
  | .negH => fun s => s.regs.get .r13 + 248
  | .negZ => fun s => s.regs.get .rbp + 1256
  | .canonZ => fun s => s.regs.get .rbp + 352
  | .mulQ => fun s => s.regs.get .rbp + 352
  | .addQ => fun s => s.regs.get .rbp + 1256
  | .pairing => fun s => s.regs.get .rbp + 1256

def CallSite.third : CallSite → Cpu → Val
  | .negY => fun s => s.regs.get .rdx
  | .canonY => fun s => s.regs.get .rdx
  | .mulP => fun s => s.regs.get .rbp + 1256
  | .addP => fun s => s.regs.get .r13 + 8
  | .negH => fun s => s.regs.get .rdx
  | .negZ => fun s => s.regs.get .rdx
  | .canonZ => fun s => s.regs.get .rdx
  | .mulQ => fun s => s.regs.get .rbp + 1256
  | .addQ => fun s => s.regs.get .r13 + 584
  | .pairing => fun s => s.regs.get .r12

def CallSite.fourth : CallSite → Cpu → Val
  | .negY => fun s => s.regs.get .rcx
  | .canonY => fun s => s.regs.get .rcx
  | .mulP => fun s => s.regs.get .rcx
  | .addP => fun s => s.regs.get .rcx
  | .negH => fun s => s.regs.get .rcx
  | .negZ => fun s => s.regs.get .rcx
  | .canonZ => fun s => s.regs.get .rcx
  | .mulQ => fun s => s.regs.get .rcx
  | .addQ => fun s => s.regs.get .rcx
  | .pairing => fun s => s.regs.get .rcx

def CallSite.slot (_site : CallSite) (s : Cpu) : Val := s.regs.get .r12

structure Prepared (adx : Bool) (site : CallSite) (s t : Cpu) : Prop where
  first : t.regs.get .rdi = site.first s
  second : t.regs.get .rsi = site.second s
  third : t.regs.get .rdx = site.third s
  fourth : t.regs.get .rcx = site.fourth s
  slot : t.regs.get .r12 = site.slot s
  point : t.regs.get .r13 = s.regs.get .r13
  stack : t.regs.get .rsp = s.regs.get .rsp
  memory : t.mem = s.mem
  live : t.ms = none
  pc : t.rip = s.rip + BitVec.ofNat 64 (site.offset - site.start)

theorem literal_lea (s : Cpu) (live : s.ms = none) :
    X86.step ⟨.lea .q .rdi {ripRel := true,disp := 10675#64},7⟩ s =
      {s with regs := s.regs.set .rdi (s.rip+10682#64),rip := s.rip+7#64} := by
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

end Crypto.Kzg.VerifyImpl.X86_64
