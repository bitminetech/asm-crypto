import Proofs.Ed25519ScalarReduce.ARMCallTrace

namespace Crypto.Ed25519.ScalarReduce.ARM64

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

open Crypto.ARM64.Imported

structure SamePublic (s t : Arm64.State) : Prop where
  input : s.readReg64 .x0 = t.readReg64 .x0
  output : s.readReg64 .x1 = t.readReg64 .x1
  stack : s.sp = t.sp
  link : s.readReg64 .lr = t.readReg64 .lr

theorem SamePublic.local_base {s t : Arm64.State} (same : SamePublic s t) :
    (localsRegion s).base = (localsRegion t).base :=
  congrArg (· - 224#64) same.stack

theorem first_call_trace {base : Addr} (a b : Invocation base) (same : SamePublic a.cpu b.cpu) :
    multiplyEvents (beforeFirstMultiply a.cpu) firstDisplacement =
      multiplyEvents (beforeFirstMultiply b.cpu) firstDisplacement := by
  obtain ⟨a0, a1, a2, a3, _, _, asp, apc, _, alive⟩ := a.first_arguments
  obtain ⟨b0, b1, b2, b3, _, _, bsp, bpc, _, blive⟩ := b.first_arguments
  obtain ⟨_, preA⟩ := a.first_prefix_replays
  obtain ⟨_, preB⟩ := b.first_prefix_replays
  have localSame := same.local_base
  have args : SameArguments (beforeFirstMultiply a.cpu) (beforeFirstMultiply b.cpu) :=
    ⟨apc.trans bpc.symm, asp.trans (localSame.trans bsp.symm),
      a0.trans (localSame.trans b0.symm), a1.trans b1.symm, a2.trans b2.symm,
      a3.trans ((congrArg (· + 64) localSame).trans b3.symm)⟩
  exact multiply_events_public (off := 108) args apc
    (preA.keeps_code (a.code .multiply)) (preB.keeps_code (b.code .multiply))
    alive blive a.first_mul_inputs b.first_mul_inputs

private theorem Invocation.upper_code {base : Addr} (call : Invocation base) :
    (Text.program base .multiply).CodeLoaded (beforeUpperMultiply call.cpu).mem := by
  rw [call.upper_cursor.2.1]
  exact call.first_exact_events.keeps_code (call.code .multiply)

theorem upper_call_trace {base : Addr} (a b : Invocation base) (same : SamePublic a.cpu b.cpu) :
    multiplyEvents (beforeUpperMultiply a.cpu) upperDisplacement =
      multiplyEvents (beforeUpperMultiply b.cpu) upperDisplacement := by
  obtain ⟨aArgs, _, asp, apc, alive, _, _⟩ := a.upper_cursor
  obtain ⟨bArgs, _, bsp, bpc, blive, _, _⟩ := b.upper_cursor
  have localSame := same.local_base
  have args : SameArguments (beforeUpperMultiply a.cpu) (beforeUpperMultiply b.cpu) :=
    ⟨apc.trans bpc.symm, asp.trans (localSame.trans bsp.symm),
      aArgs.lhsArg.trans ((congrArg (· + 32) localSame).trans bArgs.lhsArg.symm),
      aArgs.rhsArg.trans bArgs.rhsArg.symm, aArgs.modulusArg.trans bArgs.modulusArg.symm,
      aArgs.outputArg.trans ((congrArg (· + 96) localSame).trans bArgs.outputArg.symm)⟩
  exact multiply_events_public (off := 128) args apc a.upper_code b.upper_code
    alive blive a.upper_mul_inputs b.upper_mul_inputs

private theorem Invocation.addition_code {base : Addr} (call : Invocation base) :
    (Text.program base .addition).CodeLoaded (beforeAddition call.cpu).mem := by
  rw [call.addition_cursor.2.2.2.2.1]
  exact call.upper_exact_events.keeps_code (call.code .addition)

theorem addition_call_trace {base : Addr} (a b : Invocation base) (same : SamePublic a.cpu b.cpu) :
    addEvents (beforeAddition a.cpu) additionDisplacement =
      addEvents (beforeAddition b.cpu) additionDisplacement := by
  obtain ⟨a0, a1, a2, a3, _, asp, apc, alive, _, _⟩ := a.addition_cursor
  obtain ⟨b0, b1, b2, b3, _, bsp, bpc, blive, _, _⟩ := b.addition_cursor
  have localSame := same.local_base
  have args : SameArguments (beforeAddition a.cpu) (beforeAddition b.cpu) :=
    ⟨apc.trans bpc.symm, asp.trans (localSame.trans bsp.symm),
      a0.trans ((congrArg (· + 64) localSame).trans b0.symm),
      a1.trans ((congrArg (· + 96) localSame).trans b1.symm), a2.trans b2.symm,
      a3.trans (localSame.trans b3.symm)⟩
  exact addition_events_public (off := 148) args apc a.addition_code b.addition_code
    alive blive a.addition_inputs b.addition_inputs

private theorem Invocation.final_code {base : Addr} (call : Invocation base) :
    (Text.program base .multiply).CodeLoaded (beforeFinalMultiply call.cpu).mem := by
  obtain ⟨_, _, _, resume, _, _⟩ := call.addition_native_call
  have ready : (runDecoded finalArgs (afterAddition call.cpu)).status = .Running := call.final_cursor.2.2.2.2
  have first := call.addition_exact_events
  have mid := entry_events_replay (off := 152) sites.2.2.2.2.2.2.1 resume
    (first.keeps_code (call.code .entry)) ready
  exact (first.append mid).keeps_code (call.code .multiply)

theorem final_call_trace {base : Addr} (a b : Invocation base) (same : SamePublic a.cpu b.cpu) :
    multiplyEvents (beforeFinalMultiply a.cpu) finalDisplacement =
      multiplyEvents (beforeFinalMultiply b.cpu) finalDisplacement := by
  obtain ⟨aArgs, _, asp, apc, alive⟩ := a.final_cursor
  obtain ⟨bArgs, _, bsp, bpc, blive⟩ := b.final_cursor
  have localSame := same.local_base
  have outputSame : (outputRegion a.cpu).base = (outputRegion b.cpu).base := same.output
  have args : SameArguments (beforeFinalMultiply a.cpu) (beforeFinalMultiply b.cpu) :=
    ⟨apc.trans bpc.symm, asp.trans (localSame.trans bsp.symm),
      aArgs.lhsArg.trans (localSame.trans bArgs.lhsArg.symm),
      aArgs.rhsArg.trans ((congrArg (· + 32) localSame).trans bArgs.rhsArg.symm),
      aArgs.modulusArg.trans bArgs.modulusArg.symm,
      aArgs.outputArg.trans (outputSame.trans bArgs.outputArg.symm)⟩
  exact multiply_events_public (off := 188) args apc a.final_code b.final_code
    alive blive a.final_inputs b.final_inputs

end Crypto.Ed25519.ScalarReduce.ARM64
