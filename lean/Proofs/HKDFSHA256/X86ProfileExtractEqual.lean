import Proofs.HKDFSHA256.X86ProfileExtract
import Proofs.StatelessBaseline

namespace Crypto.HKDFSHA256.X86_64.hkdf_extract_profile

open X86 Crypto.X86_64 Crypto.Reference Crypto.Baseline Crypto.HMACSHA256.X86_64
open Crypto.HMACSHA256.KeyProfile (System)

structure Invocation (fast : Bool) (os : System) (base : Val) where
  state : Cpu
  salt : ByteList
  ikm : ByteList
  saltExtent : Nat
  ikmExtent : Nat
  capacity : Nat
  authority : Authority
  caller : ProfileExtractCaller fast os base state salt ikm saltExtent ikmExtent capacity authority

abbrev Invocation.Scope {fast os base} (c : Invocation fast os base) :=
  profileExtractScope fast os base c.state c.saltExtent c.ikmExtent c.capacity

abbrev Invocation.Environment {fast os base} (c : Invocation fast os base) := Crypto.X86_64.Environment c.Scope

abbrev Invocation.Result {fast os base} (c : Invocation fast os base) (out : Cpu) :=
  ProfileExtractResult fast base c.state out c.salt c.ikm c.capacity c.Scope

def Invocation.front {fast os base} (c : Invocation fast os base) :=
  extractEntryEvents (routineAddress base extract) (c.state.regs.get .rsp)

def Invocation.tail {fast os base} (c : Invocation fast os base) :=
  extractReturnEvents (routineAddress base extract + 9#64) (c.state.regs.get .rsp - 8#64)

def Invocation.Execution {fast os base} (c : Invocation fast os base) (env : c.Environment)
    (tick : Nat) (out : Cpu) (trace : List Event) : Prop :=
  ∃ inner, ProfileExtractScheduled fast os base c.state c.saltExtent c.ikmExtent c.capacity c.authority env tick inner out ∧
    EntryTrace fast os base (extractCallee base c.state) c.salt c.ikm c.saltExtent c.capacity
      (profileEntryAuthority fast os base (extractCallee base c.state) c.saltExtent c.ikmExtent c.capacity c.authority) inner ∧
    trace = c.front ++ inner ++ c.tail ∧
    trace.getLast? = c.tail.getLast? ∧
    ∀ e ∈ trace, CallAccess c.Scope (ReportedAccess e.1 e.2.1 e.2.2)

def identityEnvironment {fast os base} (c : Invocation fast os base) : c.Environment where
  memory _ s := s.mem
  event _ _ := ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩
  keeps _ _ _ _ := rfl
  permitted _ _ := ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

def SamePublic {fast os base} (c d : Invocation fast os base) : Prop :=
  c.capacity = d.capacity ∧ EntryPublic c.state d.state c.salt d.salt c.ikm d.ikm ∧
    c.state.mem.readSize .q (c.state.regs.get .rsp) = d.state.mem.readSize .q (d.state.regs.get .rsp)

def Reference (fast : Bool) (os : System) : Prop :=
  ∀ {base} (c : Invocation fast os base), ∃ out trace, c.Execution (identityEnvironment c) 0 out trace ∧ c.Result out

def Concurrency (fast : Bool) (os : System) : Prop :=
  ∀ {base} (c : Invocation fast os base) (env : c.Environment) (tick : Nat),
    ∃ out trace, c.Execution env tick out trace ∧ c.Result out

def PublicPair (fast : Bool) (os : System) : Prop :=
  ∀ {base} (c d : Invocation fast os base) (_ : SamePublic c d)
    (envC : c.Environment) (envD : d.Environment) (tickC tickD : Nat),
    ∃ a b trace, c.Execution envC tickC a trace ∧ d.Execution envD tickD b trace ∧
      c.Result a ∧ d.Result b ∧ a.rip = b.rip

def Count (fast : Bool) (os : System) : Prop :=
  ∀ {base} (c : Invocation fast os base), ∃ bound : Nat,
    bound = 4 + entryInstructionCount fast os base (extractCallee base c.state) c.salt c.ikm c.capacity ∧
    ∀ (d : Invocation fast os base) (_ : SamePublic c d) (env : d.Environment) (tick : Nat),
      ∃ out trace, d.Execution env tick out trace ∧ trace.length = bound

def Disclosure (fast : Bool) (os : System) : Prop :=
  ∀ {base} (c : Invocation fast os base) (env : c.Environment) (tick : Nat) {out trace}
    (_ : c.Execution env tick out trace), ∀ e ∈ trace, CallAccess c.Scope (ReportedAccess e.1 e.2.1 e.2.2)

def Effects (fast : Bool) (os : System) : Prop :=
  ∀ {base} (c : Invocation fast os base) (env : c.Environment) (tick : Nat) {out trace}
    (_ : c.Execution env tick out trace), ∀ e ∈ trace,
      (∀ s i, ¬ DataRace (ReportedAccess e.1 e.2.1 e.2.2) (env.event i s)) ∧
      (∀ p, ¬ (ReportedAccess e.1 e.2.1 e.2.2).releases p ∧ ¬ (ReportedAccess e.1 e.2.1 e.2.2).changesProtection p)

def requirements (fast : Bool) (os : System) : Stateless.Requirements where
  referenceAndSafety := Reference fast os
  concurrentExecution := Concurrency fast os
  publicControlAndAddresses := PublicPair fast os
  permittedDisclosures := Disclosure fast os
  instructionTiming := PublicPair fast os ∧ Count fast os
  leafAndEffects := Effects fast os

private theorem concurrent (fast : Bool) (os : System) : Concurrency fast os := by
  intro base c env tick
  obtain ⟨out, inner, run, path, result, owns⟩ := profile_extract_run c.caller env tick
  refine ⟨out, c.front ++ inner ++ c.tail, ⟨inner, run, path, rfl, ?_, owns⟩, result⟩
  simp only [List.getLast?_append, Invocation.tail, extractReturnEvents, staticEvents,
    extractReturnCode, rangeAddresses, List.zip_cons_cons, List.zip_nil_left, List.getLast?_cons_cons, List.getLast?_singleton, Option.some_or]

private theorem paired_trace {fast os base} {c d : Invocation fast os base} (same : SamePublic c d)
    {envC : c.Environment} {envD : d.Environment} {tickC tickD : Nat} {a b left right}
    (l : c.Execution envC tickC a left) (r : d.Execution envD tickD b right) : left = right := by
  obtain ⟨ci, _, cp, rfl, _⟩ := l
  obtain ⟨di, _, dp, rfl, _⟩ := r
  have args := same.2.1
  have inner : EntryPublic (extractCallee base c.state) (extractCallee base d.state) c.salt d.salt c.ikm d.ikm :=
    ⟨(extractCallee_stack _ _ c.caller.live).trans
        ((congrArg (· - 16#64) args.stack).trans (extractCallee_stack _ _ d.caller.live).symm),
      by rw [extractCallee_reg _ _ .rdi (by decide) c.caller.live, extractCallee_reg _ _ .rdi (by decide) d.caller.live]; exact args.key,
      by rw [extractCallee_reg _ _ .rsi (by decide) c.caller.live, extractCallee_reg _ _ .rsi (by decide) d.caller.live]; exact args.message,
      by rw [extractCallee_reg _ _ .rdx (by decide) c.caller.live, extractCallee_reg _ _ .rdx (by decide) d.caller.live]; exact args.scratch,
      by rw [extractCallee_reg _ _ .rcx (by decide) c.caller.live, extractCallee_reg _ _ .rcx (by decide) d.caller.live]; exact args.output,
      args.keyOffset, args.keyCount, args.messageOffset, args.messageCount⟩
  have eq := (same.1 ▸ cp).same_trace dp inner
  simp only [eq, Invocation.front, Invocation.tail, args.stack]

private theorem pair (fast : Bool) (os : System) : PublicPair fast os := by
  intro base c d same envC envD tickC tickD
  obtain ⟨a, left, runL, resultL⟩ := concurrent fast os c envC tickC
  obtain ⟨b, right, runR, resultR⟩ := concurrent fast os d envD tickD
  have trace := paired_trace same runL runR
  exact ⟨a, b, left, runL, trace.symm ▸ runR, resultL, resultR, resultL.link.trans (same.2.2.trans resultR.link.symm)⟩

theorem equal (fast : Bool) (os : System) : Stateless.Equal (requirements fast os) where
  referenceAndSafety := fun c => concurrent fast os c (identityEnvironment c) 0
  concurrentExecution := concurrent fast os
  publicControlAndAddresses := pair fast os
  permittedDisclosures := by intro base c env tick out trace run; exact run.choose_spec.2.2.2.2
  instructionTiming := by
    refine ⟨pair fast os, ?_⟩
    intro base c
    obtain ⟨_, trace, run, _⟩ := concurrent fast os c (identityEnvironment c) 0
    have bound : trace.length = 4 + entryInstructionCount fast os base (extractCallee base c.state) c.salt c.ikm c.capacity := by
      obtain ⟨inner, _, path, rfl, _⟩ := run
      have front : c.front.length = 2 := rfl
      have tail : c.tail.length = 2 := rfl
      simp only [List.length_append, front, tail, path.length_eq]
      omega
    refine ⟨trace.length, bound, ?_⟩
    intro d same env tick
    obtain ⟨out, other, steps, _⟩ := concurrent fast os d env tick
    exact ⟨out, other, steps, congrArg List.length (paired_trace same run steps).symm⟩
  leafAndEffects := by
    intro base c env tick out trace run e member
    have owned := run.choose_spec.2.2.2.2 e member
    exact ⟨fun s i => borrow_accesses_race_free _ _ _ owned (env.permitted i s),
      fun p => ⟨owned.2.2.1 p, owned.2.2.2 p⟩⟩

end Crypto.HKDFSHA256.X86_64.hkdf_extract_profile
