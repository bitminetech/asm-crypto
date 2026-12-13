import Proofs.HMACSHA256.ARM64AcceleratedKeySchedule
import Proofs.StatelessBaseline

namespace Crypto.HMACSHA256.ARM64.hmac_key

open Crypto.ARM64.Imported Crypto.Reference Crypto.Baseline
open KeyProfile

structure AcceleratedInvocation (os : System) (base : Addr) where
  state : Crypto.ARM64.CallFrame.State
  input : ByteList
  extent : Nat
  authority : Authority
  caller : AcceleratedKeyCaller os base state.cpu input extent authority

abbrev AcceleratedInvocation.Environment {os : System} {base : Addr} (c : AcceleratedInvocation os base) :=
  BorrowEnvironment (acceleratedKeyScope os base c.state.cpu c.extent) (fun _ => True)

def AcceleratedInvocation.Execution {os : System} {base : Addr} (c : AcceleratedInvocation os base)
    (env : c.Environment) (tick : Nat) (out : Crypto.ARM64.CallFrame.State) (trace : AcceleratedKeyTrace) : Prop :=
  AcceleratedKeyExecution os base c.state.cpu c.extent env tick out.cpu trace

def AcceleratedInvocation.Result {os : System} {base : Addr} (c : AcceleratedInvocation os base)
    (out : Crypto.ARM64.CallFrame.State) : Prop :=
  AcceleratedKeyResult c.state out c.input ∧ AcceleratedKeyFrameResult os base c.extent c.state.cpu out.cpu

private def identityEnvironment {os : System} {base : Addr} (c : AcceleratedInvocation os base) :
    c.Environment where
  advance _ s := s
  event _ _ := ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩
  cpu _ _ := rfl
  cells _ _ _ _ _ := rfl
  accesses _ _ _ := ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

private theorem same_refl {os : System} {base : Addr} (c : AcceleratedInvocation os base) :
    AcceleratedKeySamePublic c.state.cpu c.state.cpu c.input c.input := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

def traceReports : AcceleratedKeyTrace → List AccessEvent
  | .short e => e.map observedAccessEvent
  | .long front sha suffix =>
      front.map observedAccessEvent ++ sha.map Crypto.ARM64.SHA.Event.report ++ suffix.map observedAccessEvent

private theorem execution_reports {os : System} {base : Addr} {c : AcceleratedInvocation os base}
    {env : c.Environment} {tick : Nat} {out : Crypto.ARM64.CallFrame.State} {trace : AcceleratedKeyTrace}
    (run : c.Execution env tick out trace) :
    ∀ report ∈ traceReports trace, CallAccess (acceleratedKeyScope os base c.state.cpu c.extent) report := by
  intro report member
  cases trace with
  | short events =>
    obtain ⟨_, access⟩ := run
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp member
    exact access e he
  | long front sha suffix =>
    obtain ⟨_, _, _, frontAccess, _, shaAccess, _, suffixAccess⟩ := run
    change report ∈ front.map observedAccessEvent ++
      sha.map Crypto.ARM64.SHA.Event.report ++ suffix.map observedAccessEvent at member
    rcases List.mem_append.mp member with first | last
    · rcases List.mem_append.mp first with firstLocal | hash
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp firstLocal
        exact frontAccess e he
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hash
        exact shaAccess e he
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp last
      exact suffixAccess e he

def AcceleratedReference (os : System) : Prop :=
  ∀ {base} (c : AcceleratedInvocation os base),
    ∃ out trace, c.Execution (identityEnvironment c) 0 out trace ∧ c.Result out

def AcceleratedConcurrency (os : System) : Prop :=
  ∀ {base} (c : AcceleratedInvocation os base) (env : c.Environment) (tick : Nat),
    ∃ out trace, c.Execution env tick out trace ∧ c.Result out

def AcceleratedPublicPair (os : System) : Prop :=
  ∀ {base} (c d : AcceleratedInvocation os base)
    (_ : AcceleratedKeySamePublic c.state.cpu d.state.cpu c.input d.input)
    (envC : c.Environment) (envD : d.Environment) (tickC tickD : Nat),
    ∃ outC outD trace, c.Execution envC tickC outC trace ∧ d.Execution envD tickD outD trace ∧
      c.Result outC ∧ d.Result outD

def AcceleratedInstructionCount (os : System) : Prop :=
  ∀ {base} (c : AcceleratedInvocation os base),
    ∃ steps : Nat,
      ∀ (d : AcceleratedInvocation os base)
        (_ : AcceleratedKeySamePublic c.state.cpu d.state.cpu c.input d.input)
        (env : d.Environment) (tick : Nat),
        ∃ out trace, d.Execution env tick out trace ∧ trace.length = steps

def AcceleratedDisclosure (os : System) : Prop :=
  ∀ {base} (c : AcceleratedInvocation os base) (env : c.Environment) (tick : Nat)
    {out trace} (_ : c.Execution env tick out trace),
    ∀ report ∈ traceReports trace, CallAccess (acceleratedKeyScope os base c.state.cpu c.extent) report

def AcceleratedEffects (os : System) : Prop :=
  ∀ {base} (c : AcceleratedInvocation os base) (env : c.Environment) (tick : Nat)
    {out trace} (_ : c.Execution env tick out trace), ∀ report ∈ traceReports trace,
      (∀ s i, ¬DataRace report (env.event i s)) ∧
      (∀ p, ¬report.releases p ∧ ¬report.changesProtection p)

/-- Typed contract parameterized by the operating system's exact linked
AArch64 helper and the checked SHA-extension callee. -/
def acceleratedRequirements (os : System) : Stateless.Requirements where
  referenceAndSafety := AcceleratedReference os
  concurrentExecution := AcceleratedConcurrency os
  publicControlAndAddresses := AcceleratedPublicPair os
  permittedDisclosures := AcceleratedDisclosure os
  instructionTiming := AcceleratedPublicPair os ∧ AcceleratedInstructionCount os
  leafAndEffects := AcceleratedEffects os

private theorem public_pair (os : System) : AcceleratedPublicPair os := by
  intro base c d same envC envD tickC tickD
  obtain ⟨outC, outD, trace, runC, runD, resultC, resultD, frameC, frameD⟩ :=
    accelerated_key_paired_first_return os base c.state d.state c.input d.input c.extent d.extent
      c.authority d.authority c.caller d.caller same envC envD tickC tickD
  exact ⟨outC, outD, trace, runC, runD, ⟨resultC, frameC⟩, ⟨resultD, frameD⟩⟩

private theorem concurrent (os : System) : AcceleratedConcurrency os := by
  intro base c env tick
  obtain ⟨out, _, trace, run, _, result, _⟩ := public_pair os c c (same_refl c) env env tick tick
  exact ⟨out, trace, run, result⟩

theorem accelerated_equal (os : System) : Stateless.Equal (acceleratedRequirements os) where
  referenceAndSafety := fun c => concurrent os c (identityEnvironment c) 0
  concurrentExecution := concurrent os
  publicControlAndAddresses := public_pair os
  permittedDisclosures := by
    intro base c env tick out trace run
    exact execution_reports run
  instructionTiming := by
    refine ⟨public_pair os, ?_⟩
    intro base c
    obtain ⟨steps, uniform⟩ := accelerated_key_public_instruction_count os base c.state c.input c.extent c.authority c.caller
    exact ⟨steps, fun d same env tick => uniform d.state d.input d.extent d.authority d.caller same env tick⟩
  leafAndEffects := by
    intro base c env tick out trace run report member
    have owned := execution_reports run report member
    refine ⟨fun s i => borrow_accesses_race_free _ _ _ owned (env.accesses i s trivial), ?_⟩
    exact fun p => ⟨owned.2.2.1 p, owned.2.2.2 p⟩

end Crypto.HMACSHA256.ARM64.hmac_key
