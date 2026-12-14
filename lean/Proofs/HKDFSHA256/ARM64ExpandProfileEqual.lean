import Proofs.HKDFSHA256.ARM64ExpandProfileBorrow
import Proofs.StatelessBaseline

namespace Crypto.HKDFSHA256.ARM64
open Crypto.Baseline Crypto.ARM64.Imported Crypto.Reference
open Crypto.ARM64.CallFrame (State)
open Crypto.HMACSHA256 (EncodedByteList regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64
open Crypto.HMACSHA256.KeyProfile (System)

set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

abbrev ProfileInvocation.Environment {fast os base} (a : ProfileInvocation fast os base) :=
  BorrowEnvironment a.scope (fun _ => True)

def ProfileInvocation.Execution {fast os base} (a : ProfileInvocation fast os base)
    (env : a.Environment) (tick : Nat) (out : State) (trace : List InstructionObservation) : Prop :=
  ExpandScheduled fast os base env tick a.state.cpu trace out.cpu ∧
    (∀ e ∈ trace, CallAccess a.scope (observedAccessEvent e)) ∧
    ProfileObserved a trace

def ProfileInvocation.Outcome {fast os base} (a : ProfileInvocation fast os base) (out : State) : Prop :=
  ExpandResult a.buffers a.state.cpu out.cpu a.prk a.info a.length a.scope.protected ∧
    out.fpcr = a.state.fpcr ∧ FinishPlatform a.state.cpu out.cpu

def ExpandConcurrency (fast : Bool) (os : System) : Prop :=
  ∀ {base} (a : ProfileInvocation fast os base) (env : a.Environment) (tick : Nat),
    ∃ out trace, a.Execution env tick out trace ∧ a.Outcome out

def ExpandPublicPair (fast : Bool) (os : System) : Prop :=
  ∀ {base} (a b : ProfileInvocation fast os base), a.Public b →
    ∀ (envA : a.Environment) (envB : b.Environment) (tickA tickB : Nat),
    ∃ outA outB trace, a.Execution envA tickA outA trace ∧ b.Execution envB tickB outB trace ∧
      a.Outcome outA ∧ b.Outcome outB ∧ outA.cpu.pc = outB.cpu.pc

def ExpandCount (fast : Bool) (os : System) : Prop :=
  ∀ {base} (a : ProfileInvocation fast os base), ∃ bound : Nat,
    ∀ (b : ProfileInvocation fast os base), a.Public b →
      ∀ (env : b.Environment) (tick : Nat), ∃ out trace, b.Execution env tick out trace ∧ trace.length = bound

def ExpandDisclosure (fast : Bool) (os : System) : Prop :=
  ∀ {base} (a : ProfileInvocation fast os base) (env : a.Environment) (tick : Nat) {out trace},
    a.Execution env tick out trace → ∀ e ∈ trace, CallAccess a.scope (observedAccessEvent e)

def ExpandEffects (fast : Bool) (os : System) : Prop :=
  ∀ {base} (a : ProfileInvocation fast os base) (env : a.Environment) (tick : Nat) {out trace},
    a.Execution env tick out trace → ∀ e ∈ trace,
      (∀ s i, ¬ DataRace (observedAccessEvent e) (env.event i s)) ∧
      (∀ p, ¬ (observedAccessEvent e).releases p ∧ ¬ (observedAccessEvent e).changesProtection p)

def profileRequirements (fast : Bool) (os : System) : Stateless.Requirements where
  referenceAndSafety := ∀ {base} (a : ProfileInvocation fast os base),
    ∃ out trace, a.Execution (entryIdentity a.scope) 0 out trace ∧ a.Outcome out
  concurrentExecution := ExpandConcurrency fast os
  publicControlAndAddresses := ExpandPublicPair fast os
  permittedDisclosures := ExpandDisclosure fast os
  instructionTiming := ExpandPublicPair fast os ∧ ExpandCount fast os
  leafAndEffects := ExpandEffects fast os

private theorem ProfileInvocation.resume {fast os base} (a : ProfileInvocation fast os base)
    {serial out : State} (result : a.result serial)
    (regs : CPUProjection serial.cpu = CPUProjection out.cpu)
    (memory : SameCellsOn a.scope.protected serial.cpu.mem out.cpu.mem)
    (fpcr : out.fpcr = a.state.fpcr) (platform : FinishPlatform a.state.cpu serial.cpu) : a.Outcome out := by
  have reg (r : Arm64.Reg) : out.cpu.readReg64 r = serial.cpu.readReg64 r :=
    (congrArg (fun s : Arm64.State => s.readReg64 r) regs).symm
  refine ⟨⟨(reg _).trans result.status, (congrArg Arm64.State.sp regs).symm.trans result.sp,
    (congrArg Arm64.State.pc regs).symm.trans result.pc,
    (congrArg Arm64.State.status regs).symm.trans result.live, fun i => (reg _).trans (result.saved i),
    fun failed p hp outside => (memory p hp).symm.trans (result.failure failed p trivial outside), ?_,
    fun p hp stack scratch output => (memory p hp).symm.trans (result.frame p trivial stack scratch output), ?_, ?_, ?_, ?_⟩, fpcr,
    ⟨(reg _).trans platform.x18, fun r lo hi => (congrArg (·.readVReg128 r) regs).symm.trans (platform.vectors r lo hi),
      (congrArg Arm64.State.fpsr regs).symm.trans platform.fpsr,
      (congrArg Arm64.State.tpidrEl0 regs).symm.trans platform.tls⟩⟩
  · intro success
    have room := expand_room_of_success success
    apply (result.success success).preserved (hkdfExpand_layout _ _ _ _ room.output)
      (extent := a.buffers.output.bytes) (Nat.le_refl _) a.caller.valid.output
    intro p inside
    exact (memory p (.inr (.inr (.inl inside)))).symm
  · intro ok
    have room := expand_room_of_success ok
    have enough : 129 + a.info.bytes.size ≤ a.buffers.scratch.bytes := room.scratch
    rw [← result.scratchSize ok]
    apply read64_eq_of_cells
    intro j
    have hit : a.buffers.scratch.Contains (a.buffers.scratch.base + 8#64 + BitVec.ofNat 64 j.val) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ a.caller.valid.scratch _ (by have := j.isLt; omega)
    exact (memory _ (.inr (.inl hit))).symm
  · intro ok i
    have room := expand_room_of_success ok
    have enough : 129 + a.info.bytes.size ≤ a.buffers.scratch.bytes := room.scratch
    have hit : a.buffers.scratch.Contains (a.buffers.scratch.base + 128#64 + BitVec.ofNat 64 i.val) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ a.caller.valid.scratch _ (by have := i.isLt; omega)
    rw [← result.scratchInfo ok i]
    unfold Arm64.Memory.read8
    rw [(memory _ (.inr (.inl hit))).symm]
  · intro ok prev step
    have room := expand_room_of_success ok
    have enough : 129 + a.info.bytes.size ≤ a.buffers.scratch.bytes := room.scratch
    have fit : 8 + (a.buffers.scratch.bytes - 8) ≤ a.buffers.scratch.bytes := by omega
    apply (result.scratchInner ok prev step).preserved (hkdfBlockInner_layout _ _ _ _ room.scratch)
      (Nat.le_refl _) (regionSlice_valid _ _ _ a.caller.valid.scratch fit)
    intro p inside
    have hit := regionSlice_inside _ _ _ a.caller.valid.scratch fit p inside
    exact (memory p (.inr (.inl hit))).symm
  · intro zero ok p held noStack noHeader noInfo noOutput
    exact (memory p held).symm.trans (result.zeroFrame zero ok p trivial noStack noHeader noInfo noOutput)

theorem profileExpandConcurrent (fast : Bool) (os : System) : ExpandConcurrency fast os := by
  intro base a env tick
  obtain ⟨serial, trace, path, result, observed⟩ := a.observed
  obtain ⟨out, scheduled, owned, regs, memory⟩ := a.schedule_observed path result observed env tick
  exact ⟨⟨out, serial.fpcr⟩, trace, ⟨scheduled, owned, observed⟩,
    a.resume result regs memory path.fpcr path.platform⟩

private theorem profileExpandPair (fast : Bool) (os : System) : ExpandPublicPair fast os := by
  intro base a b same envA envB tickA tickB
  obtain ⟨outA, left, first, resultA⟩ := profileExpandConcurrent fast os a envA tickA
  obtain ⟨outB, right, second, resultB⟩ := profileExpandConcurrent fast os b envB tickB
  have eq := first.2.2.same_trace second.2.2 same
  exact ⟨outA, outB, left, first, eq.symm ▸ second, resultA, resultB,
    resultA.1.pc.trans (same.2.2.trans resultB.1.pc.symm)⟩

theorem profile_expand_equal (fast : Bool) (os : System) : Stateless.Equal (profileRequirements fast os) where
  referenceAndSafety := fun a => profileExpandConcurrent fast os a (entryIdentity a.scope) 0
  concurrentExecution := profileExpandConcurrent fast os
  publicControlAndAddresses := profileExpandPair fast os
  permittedDisclosures := by intro base a env tick out trace run; exact run.2.1
  instructionTiming := by
    refine ⟨profileExpandPair fast os, ?_⟩
    intro base a
    obtain ⟨_, left, first, _⟩ := profileExpandConcurrent fast os a (entryIdentity a.scope) 0
    refine ⟨left.length, ?_⟩
    intro b same env tick
    obtain ⟨out, right, second, _⟩ := profileExpandConcurrent fast os b env tick
    exact ⟨out, right, second, congrArg List.length (first.2.2.same_trace second.2.2 same).symm⟩
  leafAndEffects := by
    intro base a env tick out trace run e member
    have owned := run.2.1 e member
    exact ⟨fun s i => borrow_accesses_race_free _ _ _ owned (env.accesses i s trivial),
      fun p => ⟨owned.2.2.1 p, owned.2.2.2 p⟩⟩

end Crypto.HKDFSHA256.ARM64
