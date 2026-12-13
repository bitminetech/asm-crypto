import Proofs.HMACSHA256.ARM64FinishSchedule
import Proofs.StatelessBaseline

namespace Crypto.HMACSHA256.ARM64.hmac_finish

open Crypto.ARM64.Imported Crypto.ARM64.CallFrame Crypto.Reference Crypto.Baseline
open KeyProfile

structure Invocation (fast : Bool) (os : System) (base : Addr) where
  state : State
  inner : ByteList
  key : HmacKeyBlock
  extent : Nat
  authority : Authority
  caller : ProfileFinishCaller fast os base state.cpu inner key extent authority

abbrev Invocation.Scope {fast os base} (c : Invocation fast os base) :=
  profileFinishScope fast os base c.state.cpu c.extent

abbrev Invocation.Environment {fast os base} (c : Invocation fast os base) :=
  BorrowEnvironment c.Scope (fun _ => True)

def Invocation.Execution {fast os base} (c : Invocation fast os base) (env : c.Environment)
    (tick : Nat) (out : State) (trace : List InstructionObservation) : Prop :=
  FinishScheduledSteps fast os base env tick c.state.cpu trace out.cpu ∧
    (∀ e ∈ trace, CallAccess c.Scope (observedAccessEvent e))

def Invocation.Result {fast os base} (c : Invocation fast os base) (out : State) : Prop :=
  ProfileFinishResult c.state out c.inner c.key ∧
    (∀ p, c.Scope.protected p → ¬ (profileFinishWorkspace fast c.state.cpu).Contains p →
      ¬ (finishMac c.state.cpu).Contains p → out.cpu.mem.cells p = c.state.cpu.mem.cells p)

def identityEnvironment {fast os base} (c : Invocation fast os base) : c.Environment where
  advance _ s := s
  event _ _ := ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩
  cpu _ _ := rfl
  cells _ _ _ _ _ := rfl
  accesses _ _ _ := ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

def Reference (fast : Bool) (os : System) : Prop :=
  ∀ {base} (c : Invocation fast os base),
    (∃ out trace, c.Execution (identityEnvironment c) 0 out trace ∧ c.Result out) ∧
    ∃ out trace, FinishSerialSteps fast os base c.state trace out ∧ c.Result out ∧
      (∀ p, ¬ (profileFinishWorkspace fast c.state.cpu).Contains p → ¬ (finishMac c.state.cpu).Contains p →
        out.cpu.mem.cells p = c.state.cpu.mem.cells p)

def Concurrency (fast : Bool) (os : System) : Prop :=
  ∀ {base} (c : Invocation fast os base) (env : c.Environment) (tick : Nat),
    ∃ out trace, c.Execution env tick out trace ∧ c.Result out

def PublicPair (fast : Bool) (os : System) : Prop :=
  ∀ {base} (c d : Invocation fast os base) (_ : FinishPublic c.state.cpu d.state.cpu c.inner d.inner)
    (envC : c.Environment) (envD : d.Environment) (tickC tickD : Nat),
    ∃ outC outD trace, c.Execution envC tickC outC trace ∧ d.Execution envD tickD outD trace ∧
      c.Result outC ∧ d.Result outD

def InstructionCount (fast : Bool) (os : System) : Prop :=
  ∀ {base} (c : Invocation fast os base), ∃ bound : Nat,
    ∀ (d : Invocation fast os base) (_ : FinishPublic c.state.cpu d.state.cpu c.inner d.inner)
      (env : d.Environment) (tick : Nat),
      ∃ out trace, d.Execution env tick out trace ∧ trace.length = bound

def Disclosure (fast : Bool) (os : System) : Prop :=
  ∀ {base} (c : Invocation fast os base) (env : c.Environment) (tick : Nat)
    {out trace} (_ : c.Execution env tick out trace),
    ∀ e ∈ trace, CallAccess c.Scope (observedAccessEvent e)

def Effects (fast : Bool) (os : System) : Prop :=
  ∀ {base} (c : Invocation fast os base) (env : c.Environment) (tick : Nat)
    {out trace} (_ : c.Execution env tick out trace), ∀ e ∈ trace,
      (∀ s i, ¬ DataRace (observedAccessEvent e) (env.event i s)) ∧
      (∀ p, ¬ (observedAccessEvent e).releases p ∧ ¬ (observedAccessEvent e).changesProtection p)

def requirements (fast : Bool) (os : System) : Stateless.Requirements where
  referenceAndSafety := Reference fast os
  concurrentExecution := Concurrency fast os
  publicControlAndAddresses := PublicPair fast os
  permittedDisclosures := Disclosure fast os
  instructionTiming := PublicPair fast os ∧ InstructionCount fast os
  leafAndEffects := Effects fast os

private theorem concurrent (fast : Bool) (os : System) : Concurrency fast os := by
  intro base c env tick
  obtain ⟨out, _, body, run, owned, result, frame, _⟩ := profile_finish_scheduled c.caller env tick
  exact ⟨out, body.trace, ⟨run, owned⟩, ⟨result, frame⟩⟩

private theorem pair (fast : Bool) (os : System) : PublicPair fast os := by
  intro base c d samePublic envC envD tickC tickD
  obtain ⟨outC, _, bodyC, runC, ownedC, resultC, frameC, _⟩ :=
    profile_finish_scheduled c.caller envC tickC
  obtain ⟨outD, _, bodyD, runD, ownedD, resultD, frameD, _⟩ :=
    profile_finish_scheduled d.caller envD tickD
  have same := bodyC.same_complete_trace bodyD samePublic
  exact ⟨outC, outD, bodyC.trace, ⟨runC, ownedC⟩, same.symm ▸ ⟨runD, ownedD⟩,
    ⟨resultC, frameC⟩, ⟨resultD, frameD⟩⟩

theorem equal (fast : Bool) (os : System) : Stateless.Equal (requirements fast os) where
  referenceAndSafety := by
    intro base c
    refine ⟨concurrent fast os c (identityEnvironment c) 0, ?_⟩
    obtain ⟨out, _, body, _, run, result, frame, _, _, _⟩ :=
      profile_finish_serial fast os base c.state c.inner c.key c.extent c.authority c.caller
    exact ⟨out, body.trace, run, ⟨result, fun p _ => frame p⟩, frame⟩
  concurrentExecution := concurrent fast os
  publicControlAndAddresses := pair fast os
  permittedDisclosures := by
    intro base c env tick out trace run
    exact run.2
  instructionTiming := by
    refine ⟨pair fast os, ?_⟩
    intro base c
    obtain ⟨_, _, bodyC, _, _, _, _, _⟩ :=
      profile_finish_scheduled c.caller (identityEnvironment c) 0
    refine ⟨bodyC.trace.length, ?_⟩
    intro d samePublic env tick
    obtain ⟨outD, _, bodyD, runD, ownedD, _, _, _⟩ := profile_finish_scheduled d.caller env tick
    exact ⟨outD, bodyD.trace, ⟨runD, ownedD⟩, congrArg List.length (bodyC.same_complete_trace bodyD samePublic).symm⟩
  leafAndEffects := by
    intro base c env tick out trace run e member
    have owned := run.2 e member
    exact ⟨fun s i => borrow_accesses_race_free _ _ _ owned (env.accesses i s trivial),
      fun p => ⟨owned.2.2.1 p, owned.2.2.2 p⟩⟩

end Crypto.HMACSHA256.ARM64.hmac_finish
