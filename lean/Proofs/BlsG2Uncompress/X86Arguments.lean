import Proofs.BlsG2Uncompress.X86ParserSetup

set_option maxRecDepth 30000
set_option maxHeartbeats 4800000
namespace Crypto.BlsG2Uncompress.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (leaWord)

def CallSite.start : CallSite → Nat
  | .parseHigh => 0x271
  | .parseLow => 0x28c
  | .square => 0x2a6
  | .cube => 0x2b7
  | .add => 0x2d0
  | .sqrt => 0x2ec
  | .sign => 0x307
  | .negate => 0x59e

def CallSite.index : CallSite → Nat
  | .parseHigh => 166
  | .parseLow => 171
  | .square => 176
  | .cube => 179
  | .add => 183
  | .sqrt => 187
  | .sign => 192
  | .negate => 374

def twistAddress : Instr :=
  ⟨.lea .q .rsi {ripRel := true, disp := BitVec.ofNat 64 (x86TwistDelta - 0x2d8 - 7)}, 7⟩

def CallSite.arguments : CallSite → List Instr
  | .parseHigh => parserSetup true
  | .parseLow => parserSetup false
  | .square => [leaWord .rdi .rsp 0 4, leaWord .rsi .rsp 192 8]
  | .cube => [leaWord .rdi .rsp 192 8, leaWord .rsi .rsp 0 4, leaWord .rdx .rsp 288 8]
  | .add => [leaWord .rdi .rsp 288 8, twistAddress, leaWord .rdx .rsp 192 8]
  | .sqrt => [leaWord .rdi .rsp 192 8, leaWord .rsi .rsp 96 5]
  | .sign => [leaWord .rdi .rsp 96 5, leaWord .rsi .rsp 384 8]
  | .negate => [leaWord .rdi .rsp 96 5, leaWord .rsi .rbp 96 4]

theorem argument_shapes (adx : Bool) (site : CallSite) :
    ((code adx).drop site.index).take site.arguments.length = site.arguments ∧
      (((instructions adx).take site.index).map Array.size).sum = site.start ∧
      (((instructions adx).take (site.index + site.arguments.length)).map Array.size).sum = site.offset := by
  cases adx <;> cases site <;> decide +kernel

def CallSite.first : CallSite → Cpu → Val
  | .parseHigh => fun s => s.regs.get .rsp + 288
  | .parseLow => fun s => s.regs.get .rsp + 336
  | .square => fun s => s.regs.get .rsp
  | .cube => fun s => s.regs.get .rsp + 192
  | .add => fun s => s.regs.get .rsp + 288
  | .sqrt => fun s => s.regs.get .rsp + 192
  | .sign => fun s => s.regs.get .rsp + 96
  | .negate => fun s => s.regs.get .rsp + 96

def CallSite.second : CallSite → Cpu → Val
  | .parseHigh => fun s => s.regs.get .rsp + 48
  | .parseLow => fun s => s.regs.get .rsp
  | .square => fun s => s.regs.get .rsp + 192
  | .cube => fun s => s.regs.get .rsp
  | .add => fun s => s.rip + BitVec.ofNat 64 (x86TwistDelta - 0x2d0)
  | .sqrt => fun s => s.regs.get .rsp + 96
  | .sign => fun s => s.regs.get .rsp + 384
  | .negate => fun s => s.regs.get .rbp + 96

def CallSite.third : CallSite → Cpu → Val
  | .cube => fun s => s.regs.get .rsp + 288
  | .add => fun s => s.regs.get .rsp + 192
  | _ => fun s => s.regs.get .rdx

structure Prepared (site : CallSite) (s t : Cpu) : Prop where
  first : t.regs.get .rdi = site.first s
  second : t.regs.get .rsi = site.second s
  third : t.regs.get .rdx = site.third s
  input : t.regs.get .rbx = s.regs.get .rbx
  output : t.regs.get .rbp = s.regs.get .rbp
  header : t.regs.get .r12 = s.regs.get .r12
  stack : t.regs.get .rsp = s.regs.get .rsp
  memory : t.mem = s.mem
  live : t.ms = none
  pc : t.rip = s.rip + BitVec.ofNat 64 (site.offset - site.start)

private theorem twist_effect (s : Cpu) (live : s.ms = none) :
    step twistAddress s =
      { s with
        regs := s.regs.set .rsi (s.rip + BitVec.ofNat 64 (x86TwistDelta - 0x2d8))
        rip := s.rip + 7#64} := by
  rw [twistAddress, step_lea _ _ _ live]
  · simp (config := {decide := true}) [Ea.offset, Value.writeView_q,
      x86TwistDelta, BitVec.add_assoc]
  · rfl

theorem prepare_effect (site : CallSite) (s : Cpu) (live : s.ms = none) :
    Prepared site s (execute site.arguments s) := by
  cases site <;>
    simp (disch := exact live) only [CallSite.arguments, parserSetup, execute,
      List.foldl_cons, List.foldl_nil, Crypto.Poly1305.X86_64.lea_word_effect, twist_effect] <;>
    constructor <;>
    simp (config := {decide := true}) [CallSite.first, CallSite.second, CallSite.third,
      CallSite.offset, CallSite.start, x86TwistDelta, live, Regs.get_set_ne, Regs.get_set_same,
      BitVec.add_assoc]

#print axioms argument_shapes
#print axioms prepare_effect

end Crypto.BlsG2Uncompress.X86_64
