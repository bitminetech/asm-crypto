import Proofs.HKDFSHA256.ARM64ExpandExecution
import Proofs.HMACSHA256.ARM64Equal

namespace Crypto.HKDFSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Reference Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative EncodedByteList)
open Crypto.HMACSHA256.ARM64 (Addr NativeEnvironment ScheduledExecution CostedScheduledExecution
  LinkedTimingProfile savedRegister routineAddress)

structure ExpandInvocation (base : Addr) where
  state : Arm64.State
  buffers : ExpandBuffers
  prk : ByteList
  info : ByteList
  length : Nat
  caller : ExpandCall base state buffers prk info length

def ExpandInvocation.scope {base : Addr} (c : ExpandInvocation base) : BorrowScope :=
  c.buffers.scope (expandCode base)

def ExpandInvocation.Public {base : Addr} (a b : ExpandInvocation base) : Prop :=
  ExpandPublic a.buffers b.buffers a.prk a.info b.prk b.info a.length b.length ∧
    a.state.sp = b.state.sp ∧ a.state.readReg64 .lr = b.state.readReg64 .lr

theorem ExpandInvocation.scheduled {base : Addr} (c : ExpandInvocation base)
    (env : NativeEnvironment c.scope c.state) :
    ∃ out events,
      ScheduledExecution base env.schedule 0 c.state events out ∧
      events.length ≤ expandStepBound c.prk.bytes.size c.info.bytes.size ∧
      ExpandResult c.buffers c.state out c.prk c.info c.length c.scope.protected ∧
      (∀ e ∈ events, CallAccess c.scope (observedAccessEvent e)) := by
  obtain ⟨serial, events, linked, bound, result⟩ := c.caller.execution
  have native := linked.native_execution result.live
  obtain ⟨out, actual, control, cells⟩ := native.scheduled env.schedule env.permissions 0 c.state
    rfl (fun _ _ => rfl)
  have reg (r : Arm64.Reg) : out.readReg64 r = serial.readReg64 r :=
    (congrArg (fun a : Arm64.State => a.readReg64 r) control).symm
  refine ⟨out, events, actual, bound,
    ⟨(reg _).trans result.status, (congrArg Arm64.State.sp control).symm.trans result.sp,
      (congrArg Arm64.State.pc control).symm.trans result.pc,
      (congrArg Arm64.State.status control).symm.trans result.live,
      fun i => (reg _).trans (result.saved i), ?_, ?_, ?_⟩, native.borrowed_accesses env.permissions⟩
  · intro failure p held saved
    exact (cells p held).symm.trans (result.failure failure p trivial saved)
  · intro success
    have room := expand_room_of_success success
    apply (result.success success).preserved (hkdfExpand_layout _ _ _ _ room.output)
      (extent := c.buffers.output.bytes) (Nat.le_refl _) c.caller.valid.output
    intro p inside
    exact (cells p (.inr (.inr (.inl inside)))).symm
  · intro p held stack scratch output
    exact (cells p held).symm.trans (result.frame p trivial stack scratch output)

def expandSpecification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := ExpandInvocation
  Environment := fun c => NativeEnvironment c.scope c.state
  Profile := fun _ => LinkedTimingProfile
  scope := ExpandInvocation.scope
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.schedule.event
  permittedEnvironment env tick state := env.schedule.accesses tick state trivial
  result := fun {base} c out => ExpandResult c.buffers c.state out c.prk c.info c.length c.scope.protected
  stepBound c := expandStepBound c.prk.bytes.size c.info.bytes.size
  scheduled := fun {base} c env events out => ScheduledExecution base env.schedule 0 c.state events out
  costed := fun {base} c env profile events out cost => CostedScheduledExecution base profile env.schedule 0 c.state events out cost
  samePublic := ExpandInvocation.Public

theorem expand_complete : expandSpecification.Complete := by
  intro base c env
  obtain ⟨out, events, run, bound, result, access⟩ := c.scheduled env
  refine ⟨out, events, run, bound, result, ?_⟩
  intro e member a shown
  obtain rfl : a = observedAccessEvent e := List.mem_singleton.mp shown
  exact access e member

end Crypto.HKDFSHA256.ARM64
