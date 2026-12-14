import Proofs.HKDFSHA256.X86ExpandExecution
import Proofs.HMACSHA256.X86Equal

namespace Crypto.HKDFSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Reference Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (BorrowedNative regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority LinkedExecution LinkedSchedule CostedLinkedSchedule LinkedTimingProfile)

structure ExpandInvocation (base : Val) where
  state : Cpu
  buffers : ExpandBuffers
  prk : ByteList
  info : ByteList
  length : Nat
  authority : Authority
  caller : ExpandCall base authority state buffers prk info length
  rights : ScopedAuthority (buffers.scope (expandCode base)) authority

def ExpandInvocation.scope {base : Val} (c : ExpandInvocation base) : BorrowScope :=
  c.buffers.scope (expandCode base)

def ExpandInvocation.Public {base : Val} (a b : ExpandInvocation base) : Prop :=
  ExpandPublic a.buffers b.buffers a.prk a.info b.prk b.info a.length b.length ∧
    a.state.regs.get .rsp = b.state.regs.get .rsp ∧
    a.state.mem.readSize .q (a.state.regs.get .rsp) = b.state.mem.readSize .q (b.state.regs.get .rsp)

theorem ExpandInvocation.scheduled_result {base : Val} (c : ExpandInvocation base)
    (env : Environment c.scope) {serial : Cpu} {events : List Event}
    (run : LinkedExecution base c.authority c.state events serial)
    (result : ExpandResult c.buffers c.state serial c.prk c.info c.length (fun _ => True)) :
    ∃ out, LinkedSchedule base c.authority env 0 c.state events out ∧
      ExpandResult c.buffers c.state out c.prk c.info c.length c.scope.protected ∧
      platformState out = platformState c.state ∧
      ∀ e ∈ events, CallAccess c.scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  have access := run.borrowed_accesses c.rights
  obtain ⟨mem, scheduled, same⟩ := run.schedule env access 0 c.state.mem (KeepsBorrowed.refl c.scope _)
  refine ⟨{serial with mem := mem}, scheduled,
    ⟨result.status, result.sp, result.pc, result.live, result.direction, result.saved, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, run.platform, access⟩
  · intro failure p held outside
    exact (same p held).trans (result.failure failure p trivial outside)
  · intro ok
    have room := expand_room_of_status ok
    apply (result.success ok).preserved (hkdfExpand_layout _ _ _ _ room.output)
      (extent := c.buffers.output.bytes) (Nat.le_refl _) c.caller.valid.output
    intro p on
    exact congrArg (fun byte => some (none, byte)) (same p (.inr (.inr (.inl on))))
  · intro p held stack scratch output
    exact (same p held).trans (result.frame p trivial stack scratch output)
  · intro ok
    have room := expand_room_of_status ok
    have enough : 129 + c.info.bytes.size ≤ c.buffers.scratch.bytes := room.scratch
    rw [← result.scratchSize ok]
    apply Mem.readN_congr
    intro j hj
    change j < 8 at hj
    have hit : c.buffers.scratch.Contains (c.buffers.scratch.base + 8#64 + BitVec.ofNat 64 j) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ c.caller.valid.scratch _ (by omega)
    exact same _ (.inr (.inl hit))
  · intro ok i
    have room := expand_room_of_status ok
    have enough : 129 + c.info.bytes.size ≤ c.buffers.scratch.bytes := room.scratch
    have hit : c.buffers.scratch.Contains (c.buffers.scratch.base + 128#64 + BitVec.ofNat 64 i.val) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ c.caller.valid.scratch _ (by have := i.isLt; omega)
    exact (same _ (.inr (.inl hit))).trans (result.scratchInfo ok i)
  · intro ok prev step
    have room := expand_room_of_status ok
    have enough : 129 + c.info.bytes.size ≤ c.buffers.scratch.bytes := room.scratch
    have fit : 8 + (c.buffers.scratch.bytes - 8) ≤ c.buffers.scratch.bytes := by omega
    apply (result.scratchInner ok prev step).preserved (hkdfBlockInner_layout _ _ _ _ room.scratch)
      (Nat.le_refl _) (regionSlice_valid _ _ _ c.caller.valid.scratch fit)
    intro p inside
    have hit := regionSlice_inside _ _ _ c.caller.valid.scratch fit p inside
    exact congrArg (fun v => some (none, v)) ((same p (.inr (.inl hit))))
  · intro zero ok p held noStack noHeader noInfo noOutput
    exact (same p held).trans (result.zeroFrame zero ok p trivial noStack noHeader noInfo noOutput)

def expandSpecification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := ExpandInvocation
  Environment := fun c => Environment c.scope
  Profile := LinkedTimingProfile
  scope := ExpandInvocation.scope
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := fun {base} c out => ExpandResult c.buffers c.state out c.prk c.info c.length c.scope.protected ∧
    platformState out = platformState c.state
  stepBound c := expandStepBound c.prk.bytes.size c.info.bytes.size
  scheduled := fun {base} c env events out => LinkedSchedule base c.authority env 0 c.state events out
  costed c env profile events out cost := CostedLinkedSchedule profile c.authority env 0 c.state events out cost
  samePublic := ExpandInvocation.Public

theorem expand_complete : expandSpecification.Complete := by
  intro base c env
  obtain ⟨serial, events, ran, bound, result⟩ := c.caller.execution
  obtain ⟨out, actual, final, platform, access⟩ := c.scheduled_result env ran result
  refine ⟨out, events, actual, bound, ⟨final, platform⟩, ?_⟩
  intro e member a reported
  obtain rfl : a = ReportedAccess e.1 e.2.1 e.2.2 := List.mem_singleton.mp reported
  exact access e member

end Crypto.HKDFSHA256.X86_64
