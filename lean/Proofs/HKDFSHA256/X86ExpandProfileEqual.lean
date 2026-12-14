import Proofs.HKDFSHA256.X86ExpandProfileTrace
import Proofs.StatelessBaseline

namespace Crypto.HKDFSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Reference Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.KeyProfile (System)

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

abbrev ProfileInvocation.Environment {fast os base} (a : ProfileInvocation fast os base) :=
  ExpandEnvironment fast os base a.buffers a.state

def ProfileInvocation.identity {fast os base} (a : ProfileInvocation fast os base) : a.Environment where
  memory _ s := s.mem
  event _ _ := ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩
  permitted _ _ := ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩
  keeps := fun _ _ _ _ => rfl

def ProfileInvocation.Execution {fast os base} (a : ProfileInvocation fast os base)
    (env : a.Environment) (tick : Nat) (out : Cpu) (trace : List Event) : Prop :=
  ExpandProfileScheduled fast os base a.authority a.state a.buffers env tick a.state trace out ∧
    (∀ e ∈ trace, CallAccess a.scope (ReportedAccess e.1 e.2.1 e.2.2)) ∧ ProfileObserved a trace

def ProfileInvocation.Outcome {fast os base} (a : ProfileInvocation fast os base) (out : Cpu) : Prop :=
  ExpandResult a.buffers a.state out a.prk a.info a.length a.scope.protected ∧
    FinishSHAPlatform out = FinishSHAPlatform a.state

def ExpandConcurrency (fast : Bool) (os : System) : Prop :=
  ∀ {base} (a : ProfileInvocation fast os base) (env : a.Environment) (tick : Nat),
    ∃ out trace, a.Execution env tick out trace ∧ a.Outcome out

def ExpandPublicPair (fast : Bool) (os : System) : Prop :=
  ∀ {base} (a b : ProfileInvocation fast os base), a.Public b →
    ∀ (envA : a.Environment) (envB : b.Environment) (tickA tickB : Nat),
    ∃ outA outB trace, a.Execution envA tickA outA trace ∧ b.Execution envB tickB outB trace ∧
      a.Outcome outA ∧ b.Outcome outB ∧ outA.rip = outB.rip

def ExpandCount (fast : Bool) (os : System) : Prop :=
  ∀ {base} (a : ProfileInvocation fast os base), ∃ bound : Nat,
    ∀ (b : ProfileInvocation fast os base), a.Public b →
      ∀ (env : b.Environment) (tick : Nat), ∃ out trace, b.Execution env tick out trace ∧ trace.length = bound

def ExpandDisclosure (fast : Bool) (os : System) : Prop :=
  ∀ {base} (a : ProfileInvocation fast os base) (env : a.Environment) (tick : Nat) {out trace},
    a.Execution env tick out trace → ∀ e ∈ trace, CallAccess a.scope (ReportedAccess e.1 e.2.1 e.2.2)

def ExpandEffects (fast : Bool) (os : System) : Prop :=
  ∀ {base} (a : ProfileInvocation fast os base) (env : a.Environment) (tick : Nat) {out trace},
    a.Execution env tick out trace → ∀ e ∈ trace,
      (∀ s i, ¬ DataRace (ReportedAccess e.1 e.2.1 e.2.2) (env.event i s)) ∧
      (∀ p, ¬ (ReportedAccess e.1 e.2.1 e.2.2).releases p ∧ ¬ (ReportedAccess e.1 e.2.1 e.2.2).changesProtection p)

def profileRequirements (fast : Bool) (os : System) : Stateless.Requirements where
  referenceAndSafety := ∀ {base} (a : ProfileInvocation fast os base),
    ∃ out trace, a.Execution a.identity 0 out trace ∧ a.Outcome out
  concurrentExecution := ExpandConcurrency fast os
  publicControlAndAddresses := ExpandPublicPair fast os
  permittedDisclosures := ExpandDisclosure fast os
  instructionTiming := ExpandPublicPair fast os ∧ ExpandCount fast os
  leafAndEffects := ExpandEffects fast os

private theorem ProfileInvocation.resume {fast os base} (a : ProfileInvocation fast os base)
    {serial : Cpu} {out : Mem} (result : a.Result serial)
    (memory : KeepsBorrowed a.scope serial.mem.read out.read)
    (platform : FinishSHAPlatform serial = FinishSHAPlatform a.state) :
    a.Outcome {serial with mem := out} := by
  refine ⟨⟨result.status, result.sp, result.pc, result.live, result.direction, result.saved, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, platform⟩
  · intro bad p hp outside
    exact (memory p hp).trans (result.failure bad p trivial outside)
  · intro ok
    have room := expand_room_of_status ok
    apply (result.success ok).preserved (hkdfExpand_layout _ _ _ _ room.output)
      (extent := a.buffers.output.bytes) (le_refl _) a.caller.valid.output
    intro p hit
    exact congrArg (fun v => some (none, v)) (memory p (.inr (.inr (.inl hit))))
  · intro p hp stack scratch output
    exact (memory p hp).trans (result.frame p trivial stack scratch output)
  · intro ok
    have room := expand_room_of_status ok
    have enough : 129 + a.info.bytes.size ≤ a.buffers.scratch.bytes := room.scratch
    rw [← result.scratchSize ok]
    apply Mem.readN_congr
    intro j hj
    change j < 8 at hj
    have hit : a.buffers.scratch.Contains (a.buffers.scratch.base + 8#64 + BitVec.ofNat 64 j) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ a.caller.valid.scratch _ (by omega)
    exact memory _ (.inr (.inl hit))
  · intro ok i
    have room := expand_room_of_status ok
    have enough : 129 + a.info.bytes.size ≤ a.buffers.scratch.bytes := room.scratch
    have hit : a.buffers.scratch.Contains (a.buffers.scratch.base + 128#64 + BitVec.ofNat 64 i.val) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ a.caller.valid.scratch _ (by have := i.isLt; omega)
    exact (memory _ (.inr (.inl hit))).trans (result.scratchInfo ok i)
  · intro ok prev step
    have room := expand_room_of_status ok
    have enough : 129 + a.info.bytes.size ≤ a.buffers.scratch.bytes := room.scratch
    have fit : 8 + (a.buffers.scratch.bytes - 8) ≤ a.buffers.scratch.bytes := by omega
    apply (result.scratchInner ok prev step).preserved (hkdfBlockInner_layout _ _ _ _ room.scratch)
      (Nat.le_refl _) (regionSlice_valid _ _ _ a.caller.valid.scratch fit)
    intro p inside
    have hit := regionSlice_inside _ _ _ a.caller.valid.scratch fit p inside
    exact congrArg (fun v => some (none, v)) ((memory p (.inr (.inl hit))))
  · intro zero ok p held noStack noHeader noInfo noOutput
    exact (memory p held).trans (result.zeroFrame zero ok p trivial noStack noHeader noInfo noOutput)

theorem profileExpandConcurrent (fast : Bool) (os : System) : ExpandConcurrency fast os := by
  intro base a env tick
  obtain ⟨serial, trace, path, result, shape⟩ := a.observed
  obtain ⟨out, actual, cells, owned, platform⟩ := path.schedule env tick a.state.mem (fun _ _ => rfl)
  exact ⟨_, trace, ⟨actual, owned, shape⟩, a.resume result cells platform⟩

private theorem profileExpandPair (fast : Bool) (os : System) : ExpandPublicPair fast os := by
  intro base a b same envA envB tickA tickB
  obtain ⟨outA, left, first, resultA⟩ := profileExpandConcurrent fast os a envA tickA
  obtain ⟨outB, right, second, resultB⟩ := profileExpandConcurrent fast os b envB tickB
  have eq := first.2.2.same_trace second.2.2 same
  exact ⟨outA, outB, left, first, eq.symm ▸ second, resultA, resultB,
    resultA.1.pc.trans (same.2.2.trans resultB.1.pc.symm)⟩

theorem profile_expand_equal (fast : Bool) (os : System) : Stateless.Equal (profileRequirements fast os) where
  referenceAndSafety := fun a => profileExpandConcurrent fast os a a.identity 0
  concurrentExecution := profileExpandConcurrent fast os
  publicControlAndAddresses := profileExpandPair fast os
  permittedDisclosures := by intro base a env tick out trace run; exact run.2.1
  instructionTiming := by
    refine ⟨profileExpandPair fast os, ?_⟩
    intro base a
    obtain ⟨_, left, first, _⟩ := profileExpandConcurrent fast os a a.identity 0
    refine ⟨left.length, ?_⟩
    intro b same env tick
    obtain ⟨out, right, second, _⟩ := profileExpandConcurrent fast os b env tick
    exact ⟨out, right, second, congrArg List.length (first.2.2.same_trace second.2.2 same).symm⟩
  leafAndEffects := by
    intro base a env tick out trace run e member
    have owned := run.2.1 e member
    exact ⟨fun s i => borrow_accesses_race_free _ _ _ owned (env.permitted i s),
      fun p => ⟨owned.2.2.1 p, owned.2.2.2 p⟩⟩

end Crypto.HKDFSHA256.X86_64
