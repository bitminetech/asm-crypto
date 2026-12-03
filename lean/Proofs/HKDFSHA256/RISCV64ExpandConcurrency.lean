import Proofs.HKDFSHA256.RISCV64ExpandExecution
import Proofs.HMACSHA256.RISCV64SymbolicEqual

namespace Crypto.HKDFSHA256.RISCV64

open Crypto.RISCV64 Crypto.Reference Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (NativeEnvironment LinkedTimingProfile ScheduledExecution CostedScheduledExecution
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

theorem ExpandInvocation.scheduled_result {base : Addr} (c : ExpandInvocation base)
    (env : NativeEnvironment c.scope c.state) {serial : CPU} {events : List (List Access)}
    (run : ProgramExecution base c.state events serial)
    (result : ExpandResult c.buffers c.state serial c.prk c.info c.length (fun _ => True)) :
    ∃ out, ScheduledExecution base env.schedule 0 c.state events out ∧
      ExpandResult c.buffers c.state out c.prk c.info c.length c.scope.protected ∧
      (∀ e ∈ events, ∀ a ∈ e, CallAccess c.scope (memoryEvent a)) := by
  obtain ⟨out, actual, same⟩ := run.scheduled_borrowed c.scope env.permissions c.caller.shaCode.executable env.schedule 0
  have reg (r : Reg) : out.reg r = serial.reg r := by simp only [CPU.reg, ← same.registers]
  refine ⟨out, actual, ⟨(reg _).trans result.status, (reg _).trans result.sp,
    same.pc.symm.trans result.pc, fun i => (reg _).trans (result.saved i), ?_, ?_, ?_⟩,
    run.borrowed_accesses c.scope env.permissions⟩
  · intro fail p held off
    exact (same.memory p held).symm.trans (result.failure fail p trivial off)
  · intro ok
    have room := expand_room_of_status ok
    apply (result.success ok).preserved (hkdfExpand_layout _ _ _ _ room.output)
      (extent := c.buffers.output.bytes) (Nat.le_refl _) c.caller.valid.output
    intro p inside
    exact (same.memory p (.inr (.inr (.inl inside)))).symm
  · intro p held stack scratch output
    exact (same.memory p held).symm.trans (result.frame p trivial stack scratch output)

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
