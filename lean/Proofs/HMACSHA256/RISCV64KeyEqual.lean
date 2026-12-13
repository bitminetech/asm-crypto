import Proofs.HMACSHA256.RISCV64KeySailPlacement
import Proofs.StatelessBaseline

namespace Crypto.HMACSHA256.RISCV64.hmac_key

open Crypto.RISCV64 Crypto.RISCV64.SailPort Crypto.Reference Crypto.Baseline

structure KeySailInvocation (base : Addr) where
  state : CPU
  machine : Machine
  input : ByteList
  extent : Nat
  caller : KeyCall base state input extent
  board : ScalarBoard machine
  original : StateAgrees machine state
  code : KeySailCode base state
  placement : KeySailPlacement base
  ram : ∀ p, (keySailBorrow base state extent).protected p → 0x80000000 ≤ p.toNat ∧ p.toNat < 0x100000000

abbrev KeySailInvocation.Environment {base : Addr} (c : KeySailInvocation base) :=
  KeySailEnvironment (keySailBorrow base c.state c.extent)

def KeySailInvocation.Execution {base : Addr} (c : KeySailInvocation base)
    (env : c.Environment) (tick : Nat) (out : CPU) (machine : Machine) (trace : List (List Access)) : Prop :=
  LinkedSailRun base env.schedule tick c.machine c.state trace machine out ∧
    KeyOwned base (keySailBorrow base c.state c.extent) trace

def KeySailInvocation.Result {base : Addr} (c : KeySailInvocation base) (out : CPU) (machine : Machine) : Prop :=
  KeySailResult c.state out c.input (keySailBorrow base c.state c.extent) ∧
    StateAgrees machine out ∧ SystemRegistersAgree c.machine machine

def keySerialEnvironment {base : Addr} (c : KeySailInvocation base) : c.Environment where
  schedule := ⟨fun _ s => s.mem, fun _ _ _ _ => rfl⟩
  effect _ _ := ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩
  allowed _ _ := ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

def KeySailSamePublic {base : Addr} (c d : KeySailInvocation base) : Prop :=
  c.state.reg 2#5 = d.state.reg 2#5 ∧ c.state.reg 1#5 = d.state.reg 1#5 ∧
    c.state.reg 10#5 = d.state.reg 10#5 ∧ c.state.reg 11#5 = d.state.reg 11#5 ∧
    c.input.offset = d.input.offset ∧ c.input.bytes.size = d.input.bytes.size

def KeySailReference : Prop :=
  ∀ {base} (c : KeySailInvocation base),
    ∃ out machine trace, c.Execution (keySerialEnvironment c) 0 out machine trace ∧
      c.Result out machine ∧ trace.length ≤ keyStepBound c.input.bytes.size ∧
      ∀ p, ¬ (keyWorkspace c.state).Contains p → ¬ (keyBlockRegion c.state).Contains p →
        out.mem.cells p = c.state.mem.cells p

def KeySailConcurrency : Prop :=
  ∀ {base} (c : KeySailInvocation base) (env : c.Environment) (tick : Nat),
    ∃ out machine trace, c.Execution env tick out machine trace ∧ c.Result out machine

def KeySailPublicPair : Prop :=
  ∀ {base} (c d : KeySailInvocation base) (_ : KeySailSamePublic c d)
    (envC : c.Environment) (envD : d.Environment) (tickC tickD : Nat),
    ∃ outC outD finalC finalD trace, c.Execution envC tickC outC finalC trace ∧ d.Execution envD tickD outD finalD trace ∧
      c.Result outC finalC ∧ d.Result outD finalD ∧ outC.pc = outD.pc

def KeySailCount : Prop :=
  ∀ {base} (c : KeySailInvocation base),
    ∃ steps : Nat, steps ≤ keyStepBound c.input.bytes.size ∧
      ∀ (d : KeySailInvocation base) (_ : KeySailSamePublic c d) (env : d.Environment) (tick : Nat),
        ∃ out machine trace, d.Execution env tick out machine trace ∧ trace.length = steps

def KeySailDisclosure : Prop :=
  ∀ {base} (c : KeySailInvocation base) (env : c.Environment) (tick : Nat)
    {out machine trace} (_ : c.Execution env tick out machine trace),
    ∀ event ∈ trace, ∀ a ∈ event, CallAccess (keySailBorrow base c.state c.extent) (memoryEvent a)

def KeySailEffects : Prop :=
  ∀ {base} (c : KeySailInvocation base) (env : c.Environment) (tick : Nat)
    {out machine trace} (_ : c.Execution env tick out machine trace),
    ∀ event ∈ trace, ∀ a ∈ event,
      (∀ s i, ¬DataRace (memoryEvent a) (env.effect i s)) ∧
      (∀ p, ¬(memoryEvent a).releases p ∧ ¬(memoryEvent a).changesProtection p)

def narrowRequirements : Stateless.Requirements where
  referenceAndSafety := KeySailReference
  concurrentExecution := KeySailConcurrency
  publicControlAndAddresses := KeySailPublicPair
  permittedDisclosures := KeySailDisclosure
  instructionTiming := KeySailPublicPair ∧ KeySailCount
  leafAndEffects := KeySailEffects

private theorem real_run {base : Addr} (c : KeySailInvocation base) (env : c.Environment) (tick : Nat) :
    ∃ out machine trace, c.Execution env tick out machine trace ∧ c.Result out machine ∧
      KeyTraceAt base c.state c.input c.extent trace ∧ trace.length ≤ keyStepBound c.input.bytes.size := by
  obtain ⟨out, trace, run, owned, shape, bound, result⟩ :=
    key_sail_scheduled c.caller env tick c.placement.sha_valid
  have placed := run.key_placed c.board c.code c.placement (fun _ h => .inl (.inl h)) c.ram owned
  obtain ⟨machine, actual, view, system⟩ := placed.observed c.board (fun _ _ => rfl) c.original
  exact ⟨out, machine, trace, ⟨actual, owned⟩, ⟨result, view, system⟩, shape, bound⟩

private theorem matching_trace {base : Addr} {c d : KeySailInvocation base} {traceC traceD : List (List Access)}
    (same : KeySailSamePublic c d) (l : KeyTraceAt base c.state c.input c.extent traceC)
    (r : KeyTraceAt base d.state d.input d.extent traceD) : traceC = traceD := by
  obtain ⟨sp, _, input, out, offset, count⟩ := same
  exact key_same_trace ⟨c.extent, l⟩ ⟨d.extent, r⟩ (c.caller.pc.trans d.caller.pc.symm) sp input out offset count

private theorem public_pair : KeySailPublicPair := by
  intro base c d same envC envD tickC tickD
  obtain ⟨outC, finalC, traceC, left, resultC, shapeC, _⟩ := real_run c envC tickC
  obtain ⟨outD, finalD, traceD, right, resultD, shapeD, _⟩ := real_run d envD tickD
  have equal := matching_trace same shapeC shapeD
  subst traceD
  exact ⟨outC, outD, finalC, finalD, traceC, left, right, resultC, resultD,
    resultC.1.returnPC.trans (same.2.1.trans resultD.1.returnPC.symm)⟩

private theorem serial_steps {base : Addr} {s out : CPU} {trace : List (List Access)}
    (run : ProgramExecution base s trace out) {scope : BorrowScope} (env : KeySailEnvironment scope)
    (identity : ∀ tick st, env.schedule.advance tick st = st.mem) (tick : Nat) :
    ScheduledExecution base env.schedule tick s trace out := by
  induction run generalizing tick with
  | nil => exact .nil _ _
  | @cons s next out event trace head _ ih =>
    have unchanged : s.write (env.schedule.advance tick s) = s := by
      rw [identity]
      cases s
      rfl
    exact .cons (unchanged.symm ▸ head) (ih (tick + 1))

private theorem full_reference : KeySailReference := by
  intro base c
  obtain ⟨out, trace, run, bound, pc, sp, status, saved, bytes, frame, shape, pointers⟩ :=
    key_execution_from_caller_at base c.state c.input c.extent c.caller.pc c.caller.layout c.caller.accessible
      c.caller.sizeBound c.caller.lengthBound c.caller.encoded c.caller.resources c.caller.sha c.caller.code.loaded
      c.caller.code.aligned c.caller.code.executable c.caller.returnAligned
  have owned := key_trace_owned c.caller shape
  have scheduled := serial_steps run (keySerialEnvironment c) (fun _ _ => rfl) 0
  have placed := scheduled.key_placed c.board c.code c.placement (fun _ h => .inl (.inl h)) c.ram owned
  obtain ⟨machine, actual, view, system⟩ := placed.observed c.board (fun _ _ => rfl) c.original
  exact ⟨out, machine, trace, ⟨actual, owned⟩, ⟨⟨pc, sp, status, pointers, saved, bytes, fun p _ => frame p⟩,
    view, system⟩, bound, frame⟩

theorem narrow_equal : Stateless.Equal narrowRequirements where
  referenceAndSafety := full_reference
  concurrentExecution := by
    intro base c env tick
    obtain ⟨out, machine, trace, run, result, _, _⟩ := real_run c env tick
    exact ⟨out, machine, trace, run, result⟩
  publicControlAndAddresses := public_pair
  permittedDisclosures := by
    intro base c env tick out machine trace run event member a present
    exact (run.2 event member a present).1
  instructionTiming := by
    refine ⟨public_pair, ?_⟩
    intro base c
    obtain ⟨_, _, trace, _, _, shape, bound⟩ := real_run c (keySerialEnvironment c) 0
    refine ⟨trace.length, bound, ?_⟩
    intro d same env tick
    obtain ⟨out, machine, otherTrace, run, _, otherShape, _⟩ := real_run d env tick
    exact ⟨out, machine, otherTrace, run, congrArg List.length (matching_trace same shape otherShape).symm⟩
  leafAndEffects := by
    intro base c env tick out machine trace run event member a present
    have owned := (run.2 event member a present).1
    exact ⟨fun s i => borrow_accesses_race_free _ _ _ owned (env.allowed i s),
      fun p => ⟨owned.2.2.1 p, owned.2.2.2 p⟩⟩

end Crypto.HMACSHA256.RISCV64.hmac_key
