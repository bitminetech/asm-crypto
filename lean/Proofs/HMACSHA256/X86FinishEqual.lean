import Proofs.HMACSHA256.X86FinishSchedule
import Proofs.StatelessBaseline

namespace Crypto.HMACSHA256.X86_64.hmac_finish

open X86 Crypto.X86_64 Crypto.Reference Crypto.Baseline
open KeyProfile

structure Invocation (fast : Bool) (os : System) (base : Val) where
  state : Cpu
  inner : ByteList
  key : HmacKeyBlock
  extent : Nat
  authority : Authority
  caller : ProfileFinishCaller fast os base state inner key extent authority

abbrev Invocation.Scope {fast os base} (c : Invocation fast os base) :=
  profileFinishScope fast os base c.state c.extent

abbrev Invocation.Environment {fast os base} (c : Invocation fast os base) :=
  Crypto.X86_64.Environment c.Scope

def Invocation.Execution {fast os base} (c : Invocation fast os base) (env : c.Environment)
    (tick : Nat) (out : Cpu) (trace : List Event) : Prop :=
  ProfileFinishSchedule fast os base c.state out c.inner c.key c.extent c.authority env tick trace

def identityEnvironment {fast os base} (c : Invocation fast os base) : c.Environment where
  memory _ s := s.mem
  event _ _ := ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩
  keeps _ _ _ _ := rfl
  permitted _ _ := ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

def SamePublic {fast os base} (c d : Invocation fast os base) : Prop :=
  FinishPublic c.state d.state c.inner d.inner ∧
  c.state.mem.readSize .q (c.state.regs.get .rsp) = d.state.mem.readSize .q (d.state.regs.get .rsp)

def Reference (fast : Bool) (os : System) : Prop :=
  ∀ {base} (c : Invocation fast os base),
    (∃ out trace, c.Execution (identityEnvironment c) 0 out trace) ∧
    (∃ out, ProfileFinishSerial fast os base c.state out c.inner c.key c.extent c.authority)

def Concurrency (fast : Bool) (os : System) : Prop :=
  ∀ {base} (c : Invocation fast os base) (env : c.Environment) (tick : Nat),
    ∃ out trace, c.Execution env tick out trace

def PublicPair (fast : Bool) (os : System) : Prop :=
  ∀ {base} (c d : Invocation fast os base) (_ : SamePublic c d)
    (envC : c.Environment) (envD : d.Environment) (tickC tickD : Nat),
    ∃ outC outD trace, c.Execution envC tickC outC trace ∧ d.Execution envD tickD outD trace

def InstructionCount (fast : Bool) (os : System) : Prop :=
  ∀ {base} (c : Invocation fast os base), ∃ bound : Nat,
    bound = 50 + finishHashSteps fast c.inner + finishHashSteps fast (hmacOuter c.key (sha256 c.inner).2) ∧
    ∀ (d : Invocation fast os base) (_ : SamePublic c d)
      (env : d.Environment) (tick : Nat),
      ∃ out trace, d.Execution env tick out trace ∧ trace.length = bound

def Disclosure (fast : Bool) (os : System) : Prop :=
  ∀ {base} (c : Invocation fast os base) (env : c.Environment) (tick : Nat)
    {out trace} (_ : c.Execution env tick out trace),
    ∀ e ∈ trace, CallAccess c.Scope (ReportedAccess e.1 e.2.1 e.2.2)

def Effects (fast : Bool) (os : System) : Prop :=
  ∀ {base} (c : Invocation fast os base) (env : c.Environment) (tick : Nat)
    {out trace} (_ : c.Execution env tick out trace), ∀ e ∈ trace,
      (∀ s i, ¬ DataRace (ReportedAccess e.1 e.2.1 e.2.2) (env.event i s)) ∧
      (∀ p, ¬ (ReportedAccess e.1 e.2.1 e.2.2).releases p ∧ ¬ (ReportedAccess e.1 e.2.1 e.2.2).changesProtection p)

def requirements (fast : Bool) (os : System) : Stateless.Requirements where
  referenceAndSafety := Reference fast os
  concurrentExecution := Concurrency fast os
  publicControlAndAddresses := PublicPair fast os
  permittedDisclosures := Disclosure fast os
  instructionTiming := PublicPair fast os ∧ InstructionCount fast os
  leafAndEffects := Effects fast os

private theorem concurrent (fast : Bool) (os : System) : Concurrency fast os := by
  intro base c env tick
  obtain ⟨_, _, out, trace, run, _⟩ :=
    profile_finish_scheduled fast os base c.state c.inner c.key c.extent c.authority c.caller env tick
  exact ⟨out, trace, run⟩

private theorem traces_pair (fast : Bool) (os : System) {base : Val} (c d : Invocation fast os base)
    (samePublic : SamePublic c d) (envC : c.Environment) (envD : d.Environment) (tickC tickD : Nat) :
    ∃ outC outD trace, c.Execution envC tickC outC trace ∧ d.Execution envD tickD outD trace := by
  obtain ⟨_, bodyC, outC, traceC, runC, traceC_eq⟩ :=
    profile_finish_scheduled fast os base c.state c.inner c.key c.extent c.authority c.caller envC tickC
  obtain ⟨_, bodyD, outD, traceD, runD, traceD_eq⟩ :=
    profile_finish_scheduled fast os base d.state d.inner d.key d.extent d.authority d.caller envD tickD
  obtain ⟨first, last⟩ := bodyC.same_nested_trace bodyD samePublic.1
  have same : traceC = traceD := by
    rw [traceC_eq, traceD_eq, first, last]
    simp only [finishProfileFront, finishProfileMiddle, finishProfileTail, finishAfterPrologue,
      samePublic.1.stack, samePublic.1.key]
  exact ⟨outC, outD, traceC, runC, same.symm ▸ runD⟩

theorem equal (fast : Bool) (os : System) : Stateless.Equal (requirements fast os) where
  referenceAndSafety := fun c =>
    ⟨concurrent fast os c (identityEnvironment c) 0, profile_finish_serial c.caller⟩
  concurrentExecution := concurrent fast os
  publicControlAndAddresses := traces_pair fast os
  permittedDisclosures := by
    intro base c env tick out trace run
    exact run.owned
  instructionTiming := by
    refine ⟨traces_pair fast os, ?_⟩
    intro base c
    obtain ⟨_, bodyC, _, traceC, _, traceC_eq⟩ :=
      profile_finish_scheduled fast os base c.state c.inner c.key c.extent c.authority c.caller (identityEnvironment c) 0
    refine ⟨traceC.length, profile_finish_instruction_count bodyC traceC_eq, ?_⟩
    intro d samePublic env tick
    obtain ⟨_, bodyD, outD, traceD, runD, traceD_eq⟩ :=
      profile_finish_scheduled fast os base d.state d.inner d.key d.extent d.authority d.caller env tick
    obtain ⟨first, last⟩ := bodyC.same_nested_trace bodyD samePublic.1
    refine ⟨outD, traceD, runD, congrArg List.length ?_⟩
    rw [traceC_eq, traceD_eq, first, last]
    simp only [finishProfileFront, finishProfileMiddle, finishProfileTail, finishAfterPrologue,
      samePublic.1.stack, samePublic.1.key]
  leafAndEffects := by
    intro base c env tick out trace run e member
    have owned := run.owned e member
    exact ⟨fun s i => borrow_accesses_race_free _ _ _ owned (env.permitted i s),
      fun p => ⟨owned.2.2.1 p, owned.2.2.2 p⟩⟩

end Crypto.HMACSHA256.X86_64.hmac_finish
