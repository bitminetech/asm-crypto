import Proofs.HMACSHA256.ARM64ScalarKeyPair
import Proofs.StatelessBaseline

namespace Crypto.HMACSHA256.ARM64.hmac_key

open Crypto.ARM64.Imported Crypto.Reference Crypto.Baseline
open KeyProfile

structure ScalarInvocation (os : System) (base : Addr) where
  state : Crypto.ARM64.CallFrame.State
  input : ByteList
  extent : Nat
  authority : Authority
  caller : ProfileKeyCaller false os base state.cpu input extent authority

abbrev ScalarInvocation.Environment {os : System} {base : Addr} (c : ScalarInvocation os base) :=
  BorrowEnvironment (profileKeyScope false os base c.state.cpu c.extent) (fun _ => True)

def ScalarInvocation.Execution {os : System} {base : Addr} (c : ScalarInvocation os base)
    (env : c.Environment) (tick : Nat) (out : Crypto.ARM64.CallFrame.State) (trace : ScalarKeyTrace) : Prop :=
  ScalarKeyExecution os base c.state.cpu c.input c.extent env tick out.cpu trace

def ScalarInvocation.Result {os : System} {base : Addr} (c : ScalarInvocation os base)
    (out : Crypto.ARM64.CallFrame.State) : Prop :=
  AcceleratedKeyResult c.state out c.input ∧ ProfileKeyFrameResult false os base c.extent c.state.cpu out.cpu

private def identityEnvironment {os : System} {base : Addr} (c : ScalarInvocation os base) :
    c.Environment where
  advance _ s := s
  event _ _ := ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩
  cpu _ _ := rfl
  cells _ _ _ _ _ := rfl
  accesses _ _ _ := ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

private theorem same_refl {os : System} {base : Addr} (c : ScalarInvocation os base) :
    AcceleratedKeySamePublic c.state.cpu c.state.cpu c.input c.input := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

def scalarTraceReports (trace : ScalarKeyTrace) : List AccessEvent :=
  trace.events.map observedAccessEvent

private theorem execution_reports {os : System} {base : Addr} {c : ScalarInvocation os base}
    {env : c.Environment} {tick : Nat} {out : Crypto.ARM64.CallFrame.State} {trace : ScalarKeyTrace}
    (run : c.Execution env tick out trace) :
    ∀ report ∈ scalarTraceReports trace, CallAccess (profileKeyScope false os base c.state.cpu c.extent) report := by
  intro report member
  obtain ⟨event, observed, rfl⟩ := List.mem_map.mp member
  exact run.1 event observed

def ScalarReference (os : System) : Prop :=
  ∀ {base} (c : ScalarInvocation os base),
    ∃ out trace, c.Execution (identityEnvironment c) 0 out trace ∧ c.Result out

def ScalarConcurrency (os : System) : Prop :=
  ∀ {base} (c : ScalarInvocation os base) (env : c.Environment) (tick : Nat),
    ∃ out trace, c.Execution env tick out trace ∧ c.Result out

def ScalarPublicPair (os : System) : Prop :=
  ∀ {base} (c d : ScalarInvocation os base)
    (_ : AcceleratedKeySamePublic c.state.cpu d.state.cpu c.input d.input)
    (envC : c.Environment) (envD : d.Environment) (tickC tickD : Nat),
    ∃ outC outD trace, c.Execution envC tickC outC trace ∧ d.Execution envD tickD outD trace ∧
      c.Result outC ∧ d.Result outD

def ScalarInstructionCount (os : System) : Prop :=
  ∀ {base} (c : ScalarInvocation os base),
    ∃ steps : Nat,
      ∀ (d : ScalarInvocation os base)
        (_ : AcceleratedKeySamePublic c.state.cpu d.state.cpu c.input d.input)
        (env : d.Environment) (tick : Nat),
        ∃ out trace, d.Execution env tick out trace ∧ trace.length = steps

def ScalarDisclosure (os : System) : Prop :=
  ∀ {base} (c : ScalarInvocation os base) (env : c.Environment) (tick : Nat)
    {out trace} (_ : c.Execution env tick out trace),
    ∀ report ∈ scalarTraceReports trace, CallAccess (profileKeyScope false os base c.state.cpu c.extent) report

def ScalarEffects (os : System) : Prop :=
  ∀ {base} (c : ScalarInvocation os base) (env : c.Environment) (tick : Nat)
    {out trace} (_ : c.Execution env tick out trace), ∀ report ∈ scalarTraceReports trace,
      (∀ s i, ¬DataRace report (env.event i s)) ∧
      (∀ p, ¬report.releases p ∧ ¬report.changesProtection p)

/-- Typed contract parameterized by the operating system's exact linked
AArch64 helper and the checked scalar SHA-256 callee. -/
def scalarRequirements (os : System) : Stateless.Requirements where
  referenceAndSafety := ScalarReference os
  concurrentExecution := ScalarConcurrency os
  publicControlAndAddresses := ScalarPublicPair os
  permittedDisclosures := ScalarDisclosure os
  instructionTiming := ScalarPublicPair os ∧ ScalarInstructionCount os
  leafAndEffects := ScalarEffects os

private theorem public_pair (os : System) : ScalarPublicPair os := by
  intro base c d same envC envD tickC tickD
  obtain ⟨outC, outD, trace, runC, runD, resultC, resultD, frameC, frameD, _⟩ :=
    scalar_key_paired_first_return os base c.state d.state c.input d.input c.extent d.extent
      c.authority d.authority c.caller d.caller same envC envD tickC tickD
  exact ⟨outC, outD, trace, runC, runD, ⟨resultC, frameC⟩, ⟨resultD, frameD⟩⟩

private theorem concurrent (os : System) : ScalarConcurrency os := by
  intro base c env tick
  obtain ⟨out, _, trace, run, _, result, _⟩ := public_pair os c c (same_refl c) env env tick tick
  exact ⟨out, trace, run, result⟩

theorem scalar_equal (os : System) : Stateless.Equal (scalarRequirements os) where
  referenceAndSafety := fun c => concurrent os c (identityEnvironment c) 0
  concurrentExecution := concurrent os
  publicControlAndAddresses := public_pair os
  permittedDisclosures := by
    intro base c env tick out trace run
    exact execution_reports run
  instructionTiming := by
    refine ⟨public_pair os, ?_⟩
    intro base c
    refine ⟨scalarKeyInstructionCount c.input.bytes.size, ?_⟩
    intro d same env tick
    obtain ⟨_, out, trace, _, run, _, _, _, _, count⟩ :=
      scalar_key_paired_first_return os base c.state d.state c.input d.input c.extent d.extent
        c.authority d.authority c.caller d.caller same (identityEnvironment c) env 0 tick
    exact ⟨out, trace, run, count⟩
  leafAndEffects := by
    intro base c env tick out trace run report member
    have owned := execution_reports run report member
    refine ⟨fun s i => borrow_accesses_race_free _ _ _ owned (env.accesses i s trivial), ?_⟩
    exact fun p => ⟨owned.2.2.1 p, owned.2.2.2 p⟩

/-- Arbitrary FPCR is carried unchanged across the scheduled helper
including its actual linked scalar SHA-256 call. -/
theorem scalar_framed (os : System) {base : Addr} (c : ScalarInvocation os base)
    (env : c.Environment) (tick : Nat) :
    ∃ out trace, c.Execution env tick out trace ∧ out.fpcr = c.state.fpcr ∧ c.Result out := by
  obtain ⟨out, trace, run, result⟩ := (scalar_equal os).concurrentExecution c env tick
  exact ⟨out, trace, run, result.1.fpcr, result⟩

end Crypto.HMACSHA256.ARM64.hmac_key
