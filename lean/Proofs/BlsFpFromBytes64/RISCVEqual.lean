import Proofs.BlsFpFromBytes64.RISCVComplete
import Proofs.HMACSHA256.RISCV64SailCall

namespace Crypto.BlsFpFromBytes64.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (OwnedTiming PlacedSailTransfer)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Mul (read_field_agree)
open Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)

structure Invocation.Environment {base : Addr} (c : Invocation base) where
  schedule : MemorySchedule (scopeAt base c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scopeAt base c.cpu) (event tick state)

private theorem transported {base : Addr} (c : Invocation base) {out : CPU}
    (agree : BorrowAgreement (scopeAt base c.cpu).protected (returned c.cpu) out)
    (native : NativeResult c (returned c.cpu)) : NativeResult c out := by
  have regs (r : Reg) : out.reg r = (returned c.cpu).reg r := by simp only [CPU.reg, agree.registers]
  have word : readWords out.mem (output c.cpu).base = readWords (returned c.cpu).mem (output c.cpu).base := by
    apply read_field_agree _ c.outputValid
    intro p hp
    exact (agree.memory p (.inr (.inl hp))).symm
  exact ⟨(congrArg Crypto.BlsFpNeg.Words.value word).trans native.value, agree.pc.symm.trans native.pc,
    (regs _).trans native.stack, fun i => (regs _).trans (native.saved i),
    ⟨(regs _).trans native.platform.1, (regs _).trans native.platform.2⟩,
    fun p held outside => (agree.memory p held).symm.trans (native.shared p held outside)⟩

private theorem complete_call {base : Addr} (c : Invocation base) (env : c.Environment) :
    ∃ out, ScheduledPath c.cpu env.schedule 0 c.cpu (trace c.cpu) out ∧ NativeResult c out ∧
      ∀ e ∈ trace c.cpu, ∀ a ∈ e, CallAccess (scopeAt base c.cpu) (memoryEvent a) := by
  obtain ⟨path, native⟩ := full_execution c
  have rights := path.borrowed_accesses c.permissions
  obtain ⟨out, scheduled, agreement⟩ :=
    path.scheduled env.schedule 0 (original_placed c) (borrowed_image c) (BorrowAgreement.refl _ _) rights
  exact ⟨out, scheduled, transported c agreement native, rights⟩

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {_base} c => scopeAt _ c.cpu
  accesses e := e.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := NativeResult
  stepBound := fun _ => traceCount
  scheduled := fun {_base} c env events out => ScheduledPath c.cpu env.schedule 0 c.cpu events out
  costed := fun {_base} c env _ events out cost =>
    ScheduledPath c.cpu env.schedule 0 c.cpu events out ∧ cost = events.length
  samePublic a b := SamePublic a.cpu b.cpu

private theorem recorded {base : Addr} (c : Invocation base) {events : List (List Access)}
    (rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess (scopeAt base c.cpu) (memoryEvent a)) :
    ∀ e ∈ events, ∀ access ∈ e.map memoryEvent, CallAccess (scopeAt base c.cpu) access := by
  intro e he access ha
  obtain ⟨a, member, rfl⟩ := List.mem_map.mp ha
  exact rights e he a member

private theorem complete_execution : specification.Complete := by
  intro base call env
  obtain ⟨out, scheduled, result, rights⟩ := complete_call call env
  exact ⟨out, trace call.cpu, scheduled, (trace_count _).le, result, recorded call rights⟩

private theorem timing : OwnedTiming specification := by
  intro base a b envA envB same _
  obtain ⟨outA, pathA, _, rightsA⟩ := complete_call a envA
  obtain ⟨outB, pathB, _, rightsB⟩ := complete_call b envB
  rw [← public_trace a b same] at pathB rightsB
  exact ⟨outA, outB, trace a.cpu, _, ⟨pathA, rfl⟩, ⟨pathB, rfl⟩, recorded a rightsA, recorded b rightsB⟩

structure SailEnvironment {base : Addr} (c : Invocation base) where
  legacy : c.Environment
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  placement : SailPlacement c.cpu (scopeAt base c.cpu)

def sailTransfer : PlacedSailTransfer specification where
  Environment := SailEnvironment
  lower env := env.legacy
  execution := fun {_base} {call} env events out actual =>
    SailRun env.legacy.schedule 0 env.machine call.cpu events actual out ∧
      StateAgrees actual out ∧ SystemRegistersAgree env.machine actual
  realize := by
    intro base call env events out path owned
    exact path.to_sail env.placement
      (fun e he a ha => owned e he (memoryEvent a) (List.mem_map_of_mem ha)) env.board env.initial

namespace bls_fp_from_bytes64

def requirements : Stateless.Requirements := sailTransfer.specification.requirements

theorem equal : Stateless.Equal requirements :=
  sailTransfer.equal complete_execution timing (fun _ => ()) (fun h => h.1)

#print axioms equal

end bls_fp_from_bytes64
end Crypto.BlsFpFromBytes64.RISCV64
