import Proofs.Ed25519ScalarReduce.X86UpperRun
import Proofs.Ed25519ScalarReduce.X86Addition

namespace Crypto.Ed25519.ScalarReduce.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.FrMul.X86_64 (DataGrants)

def beforeSum (base : Val) (s : Cpu) := execute addArgs (afterUpper base s)

structure SumArguments (base : Val) (s : Cpu) : Prop where
  cursor : (beforeSum base s).rip = base + 155#64
  stack : (beforeSum base s).regs.get .rsp = (snapshotRegion s).base
  result : (beforeSum base s).regs.get .rdi = (snapshotRegion s).base
  left : (beforeSum base s).regs.get .rsi = (snapshotRegion s).base + 64#64
  right : (beforeSum base s).regs.get .rdx = (snapshotRegion s).base + 96#64
  table : (beforeSum base s).regs.get .rcx = (poolRegion base).base
  resultPointer : (beforeSum base s).regs.get .rbx = s.regs.get .rsi
  pool : (beforeSum base s).regs.get .rbp = (poolRegion base).base
  memory : (beforeSum base s).mem = (afterUpper base s).mem
  live : (beforeSum base s).ms = none

attribute [local irreducible] afterUpper beforeUpper afterLower

theorem UpperRun.sum_arguments {base : Val} {call : Invocation base} {events answer}
    (upper : UpperRun call events answer) : SumArguments base call.cpu := by
  let s := afterUpper base call.cpu
  let out := beforeSum base call.cpu
  have args : ArgumentView s out (s.regs.get .rsp) (s.regs.get .rsp + 64)
      (s.regs.get .rsp + 96) (s.regs.get .rbp) := add_arguments s upper.live
  have cursor : out.rip = base + 155#64 := by
    have step : out.rip = s.rip + 16#64 := (middle_rip s).2.1 args.live
    rw [step, upper.pc]
    bv_omega
  exact ⟨cursor, args.stack.trans upper.stack, args.first.trans upper.stack,
    args.second.trans (congrArg (· + 64) upper.stack), args.third.trans (congrArg (· + 96) upper.stack),
    args.fourth.trans upper.pool, args.resultPointer.trans upper.output, args.modulusPointer.trans upper.pool,
    args.memory, args.live⟩

theorem addition_args_grants (call : Invocation base) (s : Cpu) : DataGrants call.authority addArgs s :=
  ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

theorem Invocation.sum_entry_path {base : Val} (call : Invocation base) :
    ∃ events, LinkedRun base call.authority call.cpu events (Site.sum.called base (beforeSum base call.cpu)) ∧
      SumArguments base call.cpu := by
  obtain ⟨events, _, upper⟩ := call.upper_run
  let s := afterUpper base call.cpu
  let pre := beforeSum base call.cpu
  have args := upper.sum_arguments
  have here : s.rip = base + BitVec.ofNat 64 139 := upper.pc
  have text := upper.path.keeps_code (call.code_rights .entry) (call.code .entry)
  obtain ⟨_, middle, _⟩ := call.entry_fragment entry_sites.2.2.1 here text (addition_args_grants call s) args.live
  have image := middle.keeps_code (call.code_rights .entry) text
  have dispatch := call.call_path .sum pre args.cursor args.stack args.live image
  exact ⟨_, (upper.path.append middle).append dispatch, args⟩

end Crypto.Ed25519.ScalarReduce.X86_64
