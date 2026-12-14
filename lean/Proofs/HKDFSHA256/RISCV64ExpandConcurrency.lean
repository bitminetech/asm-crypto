import Proofs.HKDFSHA256.RISCV64ExpandExecution
import Proofs.HMACSHA256.RISCV64SymbolicEqual

namespace Crypto.HKDFSHA256.RISCV64

open Crypto.RISCV64 Crypto.Reference Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (BorrowedNative regionSlice regionSlice_inside regionSlice_valid)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.RISCV64 (within_scope NativeEnvironment LinkedTimingProfile ScheduledExecution CostedScheduledExecution
  ProgramExecution shaAddress instructionUnits)

structure ExpandInvocation (base : Addr) where
  state : CPU
  buffers : ExpandBuffers
  prk : ByteList
  info : ByteList
  length : Nat
  caller : ExpandCall base state buffers prk info length

def ExpandInvocation.scope {base : Addr} (c : ExpandInvocation base) : BorrowScope :=
  c.buffers.scope (expandCode base)

def ExpandInvocation.Public {base : Addr} (a b : ExpandInvocation base) : Prop :=
  ExpandPublic a.buffers b.buffers a.prk a.info b.prk b.info a.length b.length ∧
    a.state.reg 2#5 = b.state.reg 2#5 ∧ a.state.reg 1#5 = b.state.reg 1#5

theorem ExpandInvocation.scheduled_result_from_scope {base : Addr} (c : ExpandInvocation base)
    (schedule : MemorySchedule c.scope.protected) (tick : Nat) {serial : CPU} {events : List (List Access)}
    (run : ProgramExecution base c.state events serial)
    (result : ExpandResult c.buffers c.state serial c.prk c.info c.length (fun _ => True))
    (owns : ∀ e ∈ events, ∀ a ∈ e, CallAccess c.scope (memoryEvent a))
    (shaInScope : ∀ i < codeEnd, c.scope.protected (shaAddress base + BitVec.ofNat 64 i)) :
    ∃ out, ScheduledExecution base schedule tick c.state events out ∧
      ExpandResult c.buffers c.state out c.prk c.info c.length c.scope.protected ∧
      (∀ e ∈ events, ∀ a ∈ e, CallAccess c.scope (memoryEvent a)) := by
  obtain ⟨out, actual, same⟩ := run.scheduled schedule tick (BorrowAgreement.refl _ _)
    (fun e he a ha => within_scope (owns e he a ha)) shaInScope
  have reg (r : Reg) : out.reg r = serial.reg r := by simp only [CPU.reg, ← same.registers]
  refine ⟨out, actual, ⟨(reg _).trans result.status, (reg _).trans result.sp,
    same.pc.symm.trans result.pc, fun i => (reg _).trans (result.saved i), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    owns⟩
  · intro fail p held off
    exact (same.memory p held).symm.trans (result.failure fail p trivial off)
  · intro ok
    have room := expand_room_of_status ok
    apply (result.success ok).preserved (hkdfExpand_layout _ _ _ _ room.output)
      (extent := c.buffers.output.bytes) (Nat.le_refl _) c.caller.valid.output
    intro p inside
    exact (same.memory p (.inr (.inr (.inl inside)))).symm
  · intro ok
    rw [← result.scratchSize ok]
    apply read64_eq_of_cells
    intro j
    have room := expand_room_of_status ok
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (same.memory _ (.inr (.inl (caller_region_contains_offset _ c.caller.valid.scratch _
      (by have := j.isLt; have enough : 129 + c.info.bytes.size ≤ c.buffers.scratch.bytes := room.scratch; omega))))).symm
  · intro ok i
    rw [← result.scratchInfo ok i]
    apply read8_same
    have room := expand_room_of_status ok
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (same.memory _ (.inr (.inl (caller_region_contains_offset _ c.caller.valid.scratch _
      (by have := i.isLt; have enough : 129 + c.info.bytes.size ≤ c.buffers.scratch.bytes := room.scratch; omega))))).symm
  · intro ok prev step
    have room := expand_room_of_status ok
    have min := c.caller.data.scratchMin
    let source := regionSlice c.buffers.scratch 8 (c.buffers.scratch.bytes - 8)
    have fit : 8 + (c.buffers.scratch.bytes - 8) ≤ c.buffers.scratch.bytes := by omega
    have valid : source.Valid := regionSlice_valid _ _ _ c.caller.valid.scratch fit
    apply (result.scratchInner ok prev step).preserved (hkdfBlockInner_layout _ _ _ _ room.scratch)
      (Nat.le_refl _) valid
    intro p inside
    exact (same.memory p (.inr (.inl (regionSlice_inside _ _ _ c.caller.valid.scratch fit p inside)))).symm
  · intro p held stack scratch output
    exact (same.memory p held).symm.trans (result.frame p trivial stack scratch output)

  · exact fun r hr => (reg r).trans (result.platform r hr)
  · intro zero ok p held noStack noHeader noInfo noOutput
    exact (same.memory p held).symm.trans (result.zeroFrame zero ok p trivial noStack noHeader noInfo noOutput)

theorem ExpandInvocation.scheduled_result_at {base : Addr} (c : ExpandInvocation base)
    (env : NativeEnvironment c.scope c.state) (tick : Nat) {serial : CPU} {events : List (List Access)}
    (run : ProgramExecution base c.state events serial)
    (result : ExpandResult c.buffers c.state serial c.prk c.info c.length (fun _ => True)) :
    ∃ out, ScheduledExecution base env.schedule tick c.state events out ∧
      ExpandResult c.buffers c.state out c.prk c.info c.length c.scope.protected ∧
      (∀ e ∈ events, ∀ a ∈ e, CallAccess c.scope (memoryEvent a)) := by
  apply c.scheduled_result_from_scope env.schedule tick run result
  · exact run.borrowed_accesses c.scope env.permissions
  · intro i hi
    exact env.permissions.exec _ ((Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp
      c.caller.shaCode.executable i hi)

theorem ExpandInvocation.scheduled_result {base : Addr} (c : ExpandInvocation base)
    (env : NativeEnvironment c.scope c.state) {serial : CPU} {events : List (List Access)}
    (run : ProgramExecution base c.state events serial)
    (result : ExpandResult c.buffers c.state serial c.prk c.info c.length (fun _ => True)) :
    ∃ out, ScheduledExecution base env.schedule 0 c.state events out ∧
      ExpandResult c.buffers c.state out c.prk c.info c.length c.scope.protected ∧
      (∀ e ∈ events, ∀ a ∈ e, CallAccess c.scope (memoryEvent a)) :=
  c.scheduled_result_at env 0 run result

def expandSpecification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := ExpandInvocation
  Environment := fun c => NativeEnvironment c.scope c.state
  Profile := LinkedTimingProfile
  scope := ExpandInvocation.scope
  accesses e := e.map memoryEvent
  environmentAccess env := env.effect
  permittedEnvironment env := env.allowed
  result := fun {base} c out => ExpandResult c.buffers c.state out c.prk c.info c.length c.scope.protected
  stepBound c := expandStepBound c.prk.bytes.size c.info.bytes.size
  scheduled := fun {base} c env events out => ScheduledExecution base env.schedule 0 c.state events out
  costed c env profile events out cost := CostedScheduledExecution profile env.schedule 0 c.state events out cost
  samePublic := ExpandInvocation.Public

theorem expand_complete : expandSpecification.Complete := by
  intro base c env
  obtain ⟨serial, events, ran, bound, result⟩ := c.caller.execution
  obtain ⟨out, actual, final, accesses⟩ := c.scheduled_result env ran result
  refine ⟨out, events, actual, bound, final, ?_⟩
  intro e member a shown
  obtain ⟨operand, seen, rfl⟩ := List.mem_map.mp shown
  exact accesses e member operand seen

end Crypto.HKDFSHA256.RISCV64
