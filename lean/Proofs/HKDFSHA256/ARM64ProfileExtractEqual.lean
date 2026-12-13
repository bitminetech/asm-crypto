import Proofs.HKDFSHA256.ARM64ProfileExtract
import Proofs.StatelessBaseline

namespace Crypto.HKDFSHA256.ARM64.hkdf_extract_profile

open Crypto.ARM64.Imported Crypto.Reference Crypto.Baseline
open Crypto.ARM64.CallFrame (State)
open Crypto.HMACSHA256.ARM64
open Crypto.HMACSHA256.KeyProfile (System)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

structure Invocation (fast : Bool) (os : System) (base : Addr) where
  state : State
  input : ByteList
  message : ByteList
  keyExtent : Nat
  messageExtent : Nat
  capacity : Nat
  authority : Authority
  caller : ProfileExtractCaller fast os base state.cpu input message keyExtent messageExtent capacity authority

abbrev Invocation.Scope {fast os base} (c : Invocation fast os base) :=
  profileExtractScope fast os base c.state.cpu c.keyExtent c.messageExtent c.capacity

abbrev Invocation.Environment {fast os base} (c : Invocation fast os base) :=
  BorrowEnvironment c.Scope (fun _ => True)

def Invocation.events {fast os base} (c : Invocation fast os base) (inner : List InstructionObservation) :=
  extractEntryEvents base c.state.cpu.sp ++ inner ++
    extractReturnEvents (routineAddress base extract + 12#64) (extractStack c.state.cpu) (c.state.cpu.readReg64 .lr)

def Invocation.Execution {fast os base} (c : Invocation fast os base) (env : c.Environment)
    (tick : Nat) (out : State) (trace : List InstructionObservation) : Prop :=
  (∃ inner, trace = c.events inner ∧
    ProfileExtractScheduled fast os base c.state.cpu c.keyExtent c.messageExtent c.capacity env tick inner out.cpu) ∧
  (∀ e ∈ trace, CallAccess c.Scope (observedAccessEvent e)) ∧
  trace.getLast? = some ⟨routineAddress base extract + 16#64, c.state.cpu.readReg64 .lr,
    c.state.cpu.sp, c.state.cpu.sp, []⟩

def Invocation.Result {fast os base} (c : Invocation fast os base) (out : State) : Prop :=
  ProfileExtractResult fast base c.state.cpu out.cpu c.input c.message c.capacity c.Scope ∧ out.fpcr = c.state.fpcr

def SamePublic {fast os base} (c d : Invocation fast os base) : Prop :=
  c.capacity = d.capacity ∧ EntryPublic c.state.cpu d.state.cpu c.input d.input c.message d.message

def Reference (fast : Bool) (os : System) : Prop :=
  ∀ {base} (c : Invocation fast os base),
    ∃ out trace, c.Execution (entryIdentity c.Scope) 0 out trace ∧ c.Result out

def Concurrency (fast : Bool) (os : System) : Prop :=
  ∀ {base} (c : Invocation fast os base) (env : c.Environment) (tick : Nat),
    ∃ out trace, c.Execution env tick out trace ∧ c.Result out

def PublicPair (fast : Bool) (os : System) : Prop :=
  ∀ {base} (c d : Invocation fast os base) (_ : SamePublic c d)
    (envC : c.Environment) (envD : d.Environment) (tickC tickD : Nat),
    ∃ outC outD trace, c.Execution envC tickC outC trace ∧ d.Execution envD tickD outD trace ∧
      c.Result outC ∧ d.Result outD ∧ outC.cpu.pc = outD.cpu.pc

def Disclosure (fast : Bool) (os : System) : Prop :=
  ∀ {base} (c : Invocation fast os base) (env : c.Environment) (tick : Nat) {out trace}
      (_ : c.Execution env tick out trace),
    ∀ e ∈ trace, CallAccess c.Scope (observedAccessEvent e)

def Effects (fast : Bool) (os : System) : Prop :=
  ∀ {base} (c : Invocation fast os base) (env : c.Environment) (tick : Nat) {out trace}
      (_ : c.Execution env tick out trace), ∀ e ∈ trace,
    (∀ s i, ¬ DataRace (observedAccessEvent e) (env.event i s)) ∧
    (∀ p, ¬ (observedAccessEvent e).releases p ∧ ¬ (observedAccessEvent e).changesProtection p)

private theorem callee_public {base : Addr} {s t : Arm64.State} {k l m n : ByteList}
    (same : EntryPublic s t k l m n) :
    EntryPublic (extractCallee base s) (extractCallee base t) k l m n := by
  refine ⟨rfl, ?_, rfl, ?_, ?_, ?_, ?_, same.keyOffset, same.keyCount, same.messageOffset, same.messageCount⟩
  · exact congrArg (· - 16#64) same.sp
  · simpa only [extractCallee_reg base _ 0 (by decide) (by decide)] using same.key
  · simpa only [extractCallee_reg base _ 1 (by decide) (by decide)] using same.message
  · simpa only [extractCallee_reg base _ 2 (by decide) (by decide)] using same.scratch
  · simpa only [extractCallee_reg base _ 3 (by decide) (by decide)] using same.mac

private theorem last_return {fast os base} (c : Invocation fast os base) (inner : List InstructionObservation) :
    (c.events inner).getLast? = some ⟨routineAddress base extract + 16#64, c.state.cpu.readReg64 .lr,
      c.state.cpu.sp, c.state.cpu.sp, []⟩ := by
  simp only [Invocation.events, List.getLast?_append, extractReturnEvents, Option.some_or,
    List.getLast?_cons_cons, List.getLast?_singleton, extractStack, BitVec.sub_add_cancel]
  rw [BitVec.add_assoc]
  rfl

private theorem observed_run {fast : Bool} {os : System} {base : Addr}
    (c : Invocation fast os base) (env : c.Environment) (tick : Nat) :
    ∃ (serial out : State) (inner : List InstructionObservation), c.Execution env tick out (c.events inner) ∧
      c.Result out ∧ ProfileEntrySerial fast os base ⟨extractCallee base c.state.cpu, c.state.fpcr⟩ c.input c.message
        c.keyExtent c.capacity c.authority
        (profileEntryScope fast os base (extractCallee base c.state.cpu) c.keyExtent c.messageExtent c.capacity)
        inner serial := by
  obtain ⟨actual, inner, serial, scheduled, result, path, control, owned⟩ :=
    profile_extract_run (s := c.state) c.caller env tick
  let out : State := ⟨actual, serial.fpcr⟩
  have execution : c.Execution env tick out (c.events inner) :=
    ⟨⟨inner, rfl, scheduled⟩, owned, last_return c inner⟩
  have value : c.Result out := ⟨result, control⟩
  exact ⟨serial, out, inner, execution, value, path⟩

private theorem matching {fast os base} {c d : Invocation fast os base}
    (same : SamePublic c d) {left right : List InstructionObservation} (trace : left = right) :
    c.events left = d.events right := by
  simp only [Invocation.events, extractStack, same.2.sp, same.2.link, trace]

/-- Exact retired count from the public HMAC path, plus the five wrapper
instructions. Every permitted scheduler and public-equivalent call attains it. -/
noncomputable def instructionBudget {fast os base} (c : Invocation fast os base) : Nat :=
  5 + (Classical.choose (Classical.choose_spec (Classical.choose_spec
    (observed_run c (entryIdentity c.Scope) 0)))).length

def Count (fast : Bool) (os : System) : Prop :=
  ∀ {base} (c : Invocation fast os base),
    ∀ (d : Invocation fast os base) (_ : SamePublic c d) (env : d.Environment) (tick : Nat),
      ∃ out trace, d.Execution env tick out trace ∧ trace.length = instructionBudget c

def requirements (fast : Bool) (os : System) : Stateless.Requirements where
  referenceAndSafety := Reference fast os
  concurrentExecution := Concurrency fast os
  publicControlAndAddresses := PublicPair fast os
  permittedDisclosures := Disclosure fast os
  instructionTiming := PublicPair fast os ∧ Count fast os
  leafAndEffects := Effects fast os

private theorem concurrent (fast : Bool) (os : System) : Concurrency fast os := by
  intro base c env tick
  obtain ⟨_, out, trace, run, result, _⟩ := observed_run c env tick
  exact ⟨out, c.events trace, run, result⟩

private theorem pair (fast : Bool) (os : System) : PublicPair fast os := by
  intro base c d same envC envD tickC tickD
  obtain ⟨_, outC, traceC, left, resultC, pathC⟩ := observed_run c envC tickC
  obtain ⟨_, outD, traceD, right, resultD, pathD⟩ := observed_run d envD tickD
  have traceEq := matching same (pathC.same_trace (same.1.symm ▸ pathD) (callee_public (base := base) same.2))
  exact ⟨outC, outD, c.events traceC, left, traceEq.symm ▸ right, resultC, resultD,
    resultC.1.link.trans (same.2.link.trans resultD.1.link.symm)⟩

theorem equal (fast : Bool) (os : System) : Stateless.Equal (requirements fast os) where
  referenceAndSafety := fun c => concurrent fast os c (entryIdentity c.Scope) 0
  concurrentExecution := concurrent fast os
  publicControlAndAddresses := pair fast os
  permittedDisclosures := by intro base c env tick out trace run; exact run.2.1
  instructionTiming := by
    refine ⟨pair fast os, ?_⟩
    intro base c d same env tick
    let witness := observed_run c (entryIdentity c.Scope) 0
    have path := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec witness))).2.2
    obtain ⟨_, out, other, run, _, path'⟩ := observed_run d env tick
    have trace := matching same (path.same_trace (same.1.symm ▸ path') (callee_public (base := base) same.2))
    refine ⟨out, d.events other, run, (congrArg List.length trace).symm.trans ?_⟩
    simp only [instructionBudget, witness, Invocation.events, List.length_append, extractEntryEvents,
      extractReturnEvents, List.length_cons, List.length_nil]
    omega
  leafAndEffects := by
    intro base c env tick out trace run e member
    have owned := run.2.1 e member
    exact ⟨fun s i => borrow_accesses_race_free _ _ _ owned (env.accesses i s trivial),
      fun p => ⟨owned.2.2.1 p, owned.2.2.2 p⟩⟩

theorem framed {fast os base} (c : Invocation fast os base) (env : c.Environment) (tick : Nat) :
    ∃ out trace, c.Execution env tick out trace ∧ out.fpcr = c.state.fpcr ∧
      FinishPlatform c.state.cpu out.cpu ∧ c.Result out := by
  obtain ⟨out, trace, run, result⟩ := concurrent fast os c env tick
  exact ⟨out, trace, run, result.2, result.1.platform, result⟩

end Crypto.HKDFSHA256.ARM64.hkdf_extract_profile
