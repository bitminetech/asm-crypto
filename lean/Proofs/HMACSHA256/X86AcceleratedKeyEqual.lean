import Proofs.HMACSHA256.X86AcceleratedKeyPair
import Proofs.StatelessBaseline

namespace Crypto.HMACSHA256.X86_64.hmac_key

open X86 Crypto.X86_64 Crypto.Reference Crypto.Baseline
open KeyProfile

structure AcceleratedInvocation (os : System) (base : Val) where
  state : Cpu
  input : ByteList
  extent : Nat
  authority : Authority
  caller : AcceleratedKeyCaller os base state input extent authority

abbrev AcceleratedInvocation.Environment {os : System} {base : Val} (c : AcceleratedInvocation os base) :=
  Crypto.X86_64.Environment (acceleratedKeyScope os base c.state c.extent)

def AcceleratedInvocation.Execution {os : System} {base : Val} (c : AcceleratedInvocation os base)
    (env : c.Environment) (tick : Nat) (out : Cpu) (trace : AcceleratedKeyTrace) : Prop :=
  AcceleratedKeyExecution os base c.state c.input c.extent c.authority env tick out trace

def AcceleratedInvocation.Result {os : System} {base : Val} (c : AcceleratedInvocation os base) (out : Cpu) : Prop :=
  AcceleratedKeyResult c.state out c.input (acceleratedKeyScope os base c.state c.extent) ∧
  Crypto.X86_64.SHA.stablePlatform out = Crypto.X86_64.SHA.stablePlatform c.state

private def identityEnvironment {os : System} {base : Val} (c : AcceleratedInvocation os base) :
    c.Environment where
  memory _ s := s.mem
  event _ _ := ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩
  keeps _ _ _ _ := rfl
  permitted _ _ := ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

def AcceleratedSamePublic {os : System} {base : Val} (c d : AcceleratedInvocation os base) : Prop :=
  KeyPublic c.state d.state c.input d.input ∧
  c.state.mem.readSize .q (c.state.regs.get .rsp) = d.state.mem.readSize .q (d.state.regs.get .rsp)

private theorem same_refl {os : System} {base : Val} (c : AcceleratedInvocation os base) :
    AcceleratedSamePublic c c := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

private theorem execution_reports {os : System} {base : Val} {c : AcceleratedInvocation os base}
    {env : c.Environment} {tick : Nat} {out : Cpu} {trace : AcceleratedKeyTrace}
    (run : c.Execution env tick out trace) :
    ∀ report ∈ trace.reports, CallAccess (acceleratedKeyScope os base c.state c.extent) report := by
  intro report h
  cases trace with
  | short events =>
    obtain ⟨_, _, access⟩ := run
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    exact access e he
  | long front hash suffix =>
    obtain ⟨_, _, _, _, frontAccess, _, hashAccess, _, suffixAccess⟩ := run
    simp only [AcceleratedKeyTrace.reports, List.mem_append, List.mem_map] at h
    rcases h with (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
    · exact frontAccess e he
    · exact hashAccess e he
    · exact suffixAccess e he

def AcceleratedReference (os : System) : Prop :=
  ∀ {base} (c : AcceleratedInvocation os base),
    ∃ out trace, c.Execution (identityEnvironment c) 0 out trace ∧ c.Result out

def AcceleratedConcurrency (os : System) : Prop :=
  ∀ {base} (c : AcceleratedInvocation os base) (env : c.Environment) (tick : Nat),
    ∃ out trace, c.Execution env tick out trace ∧ c.Result out

def AcceleratedPublicPair (os : System) : Prop :=
  ∀ {base} (c d : AcceleratedInvocation os base) (_ : AcceleratedSamePublic c d)
    (envC : c.Environment) (envD : d.Environment) (tickC tickD : Nat),
    ∃ outC outD trace, c.Execution envC tickC outC trace ∧ d.Execution envD tickD outD trace ∧
      c.Result outC ∧ d.Result outD ∧ outC.rip = outD.rip

def AcceleratedInstructionCount (os : System) : Prop :=
  ∀ {base} (c : AcceleratedInvocation os base),
    ∃ steps : Nat,
      ∀ (d : AcceleratedInvocation os base) (_ : AcceleratedSamePublic c d) (env : d.Environment) (tick : Nat),
        ∃ out trace, d.Execution env tick out trace ∧ trace.length = steps

def AcceleratedDisclosure (os : System) : Prop :=
  ∀ {base} (c : AcceleratedInvocation os base) (env : c.Environment) (tick : Nat)
    {out trace} (_ : c.Execution env tick out trace),
    ∀ report ∈ trace.reports, CallAccess (acceleratedKeyScope os base c.state c.extent) report

def AcceleratedEffects (os : System) : Prop :=
  ∀ {base} (c : AcceleratedInvocation os base) (env : c.Environment) (tick : Nat)
    {out trace} (_ : c.Execution env tick out trace), ∀ report ∈ trace.reports,
      (∀ s i, ¬DataRace report (env.event i s)) ∧
      (∀ p, ¬report.releases p ∧ ¬report.changesProtection p)

/-- The exact linked helper and SHA-NI callee under the original caller's grants. -/
def acceleratedRequirements (os : System) : Stateless.Requirements where
  referenceAndSafety := AcceleratedReference os
  concurrentExecution := AcceleratedConcurrency os
  publicControlAndAddresses := AcceleratedPublicPair os
  permittedDisclosures := AcceleratedDisclosure os
  instructionTiming := AcceleratedPublicPair os ∧ AcceleratedInstructionCount os
  leafAndEffects := AcceleratedEffects os

private theorem public_pair (os : System) : AcceleratedPublicPair os := by
  intro base c d same envC envD tickC tickD
  obtain ⟨outC, outD, trace, runC, runD, resultC, resultD, platformC, platformD, _⟩ :=
    accelerated_key_pair os base c.state d.state c.input d.input c.extent d.extent
      c.authority d.authority c.caller d.caller same.1 envC envD tickC tickD
  exact ⟨outC, outD, trace, runC, runD, ⟨resultC, platformC⟩, ⟨resultD, platformD⟩,
    resultC.returnPC.trans (same.2.trans resultD.returnPC.symm)⟩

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
    refine ⟨acceleratedKeyInstructionCount os base c.state c.input, ?_⟩
    intro d same env tick
    obtain ⟨_, out, trace, _, run, _, _, _, _, count⟩ :=
      accelerated_key_pair os base c.state d.state c.input d.input c.extent d.extent
        c.authority d.authority c.caller d.caller same.1 (identityEnvironment c) env 0 tick
    exact ⟨out, trace, run, count⟩
  leafAndEffects := by
    intro base c env tick out trace run report member
    have owned := execution_reports run report member
    refine ⟨fun s i => borrow_accesses_race_free _ _ _ owned (env.permitted i s), ?_⟩
    exact fun p => ⟨owned.2.2.1 p, owned.2.2.2 p⟩

end Crypto.HMACSHA256.X86_64.hmac_key
