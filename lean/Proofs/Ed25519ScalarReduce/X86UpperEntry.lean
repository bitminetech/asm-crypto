import Proofs.Ed25519ScalarReduce.X86PrefixGrants

namespace Crypto.Ed25519.ScalarReduce.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.FrMul.X86_64 (DataGrants)
open Crypto.X86_64 (Event)

def beforeUpper (base : Val) (s : Cpu) := execute mulUpperArgs (afterLower base s)

structure UpperArguments (base : Val) (s : Cpu) : Prop where
  cursor : (beforeUpper base s).rip = base + 134#64
  stack : (beforeUpper base s).regs.get .rsp = (snapshotRegion s).base
  left : (beforeUpper base s).regs.get .rdi = (snapshotRegion s).base + 32#64
  right : (beforeUpper base s).regs.get .rsi = (poolRegion base).base + 104#64
  table : (beforeUpper base s).regs.get .rdx = (poolRegion base).base
  result : (beforeUpper base s).regs.get .rcx = (snapshotRegion s).base + 96#64
  resultPointer : (beforeUpper base s).regs.get .rbx = s.regs.get .rsi
  pool : (beforeUpper base s).regs.get .rbp = (poolRegion base).base
  memory : (beforeUpper base s).mem = (afterLower base s).mem
  live : (beforeUpper base s).ms = none

theorem LowerRun.upper_arguments {base : Val} {call : Invocation base} {events answer}
    (lower : LowerRun call events answer) : UpperArguments base call.cpu := by
  let s := afterLower base call.cpu
  let out := beforeUpper base call.cpu
  have args : ArgumentView s out (s.regs.get .rsp + 32) (s.regs.get .rbp + 104)
      (s.regs.get .rbp) (s.regs.get .rsp + 96) := mulUpper_arguments s lower.live
  have cursor : out.rip = base + 134#64 := by
    have step : out.rip = s.rip + 17#64 := (middle_rip s).1 args.live
    rw [step, lower.pc]
    bv_omega
  exact ⟨cursor, args.stack.trans lower.stack, args.first.trans (congrArg (· + 32) lower.stack),
    args.second.trans (congrArg (· + 104) lower.pool), args.third.trans lower.pool,
    args.fourth.trans (congrArg (· + 96) lower.stack), args.resultPointer.trans lower.output,
    args.modulusPointer.trans lower.pool, args.memory, args.live⟩

theorem upper_args_grants (call : Invocation base) (s : Cpu) : DataGrants call.authority mulUpperArgs s :=
  ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

theorem Invocation.upper_entry_path {base : Val} (call : Invocation base) :
    ∃ events, LinkedRun base call.authority call.cpu events (Site.upperProduct.called base (beforeUpper base call.cpu)) ∧
      UpperArguments base call.cpu := by
  obtain ⟨entryEvents, lowerEvents, _, entry, lower⟩ := call.path_through_lower
  let s := afterLower base call.cpu
  let pre := beforeUpper base call.cpu
  have args := lower.upper_arguments
  have here : s.rip = base + BitVec.ofNat 64 117 := lower.pc
  have text := entry.keeps_code (call.code_rights .entry) (call.code .entry)
  obtain ⟨_, middle, _⟩ := call.entry_fragment entry_sites.2.1 here text (upper_args_grants call s) args.live
  have image := middle.keeps_code (call.code_rights .entry) text
  have dispatch := call.call_path .upperProduct pre args.cursor args.stack args.live image
  exact ⟨_, (entry.append middle).append dispatch, args⟩

end Crypto.Ed25519.ScalarReduce.X86_64
