import Proofs.BlsFp6Add.RISCVInvocation
import Proofs.BlsFp6Add.RISCVTrace
import Proofs.HMACSHA256.RISCV64SailCall

namespace Crypto.BlsFp6Add.RISCV64

open Crypto.Baseline
open Crypto.BlsFp2Add (Coefficients)
open Crypto.RISCV64 (CPU Addr Access Reg BorrowAgreement MemorySchedule memoryEvent)
open Crypto.AES128CTR.RISCV64 (observations_length)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions OwnedTiming PlacedSailTransfer frameSlot)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.BlsFpNeg.ARM64 (readWords nthWord writeWords)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.BlsFp2Add.ARM64 (lowOutside original_words words_from_read)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta caller_region_read caller_region_write)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)
open Crypto.RISCV64.SailPort

private theorem result_of {base : Addr} (c : Invocation base) {final out : CPU}
    (agree : BorrowAgreement (scopeAt c.cpu).protected final out)
    (native : Outcome c.cpu final)
    (reference : (readFp6 final.mem (destination c.cpu).base).values = expected c.cpu) :
    Result c out := by
  have sameWord (lane : Fin 3) :
      readFp2 out.mem (coefficientRegion (destination c.cpu).base lane).base =
        readFp2 final.mem (coefficientRegion (destination c.cpu).base lane).base := by
    apply fp2_bytes_agree _ _ (fp2_boundary c.boundary.dstValid lane)
    intro p held
    exact (agree.memory p (.inr (.inl (coefficient_in_full c.boundary.dstValid lane held)))).symm
  have words : readFp6 out.mem (destination c.cpu).base = readFp6 final.mem (destination c.cpu).base :=
    congrArg gatherFp6 (funext sameWord)
  have registers (r : Reg) : out.reg r = final.reg r := by simp only [CPU.reg, agree.registers]
  refine ⟨(congrArg Coefficients.values words).trans reference,
    agree.pc.symm.trans native.pc, (registers _).trans native.stack,
    fun i => (registers _).trans (native.restored i), ?_⟩
  intro p held outside dst
  exact (agree.memory p held).symm.trans (native.frame p outside dst)

set_option maxRecDepth 8192 in
private theorem complete_call {base : Addr} (c : Invocation base) (env : c.Environment) :
    ∃ out, ScheduledPath c.cpu env.schedule 0 c.cpu (observation c.cpu) out ∧ Result c out ∧
      ∀ e ∈ observation c.cpu, ∀ a ∈ e, CallAccess (scopeAt c.cpu) (memoryEvent a) := by
  have path := run c.cpu c.boundary c.placed c.access
  have rights := path.borrowed_accesses c.permissions
  obtain ⟨out, schedule, agreement⟩ := path.scheduled env.schedule 0 c.placed c.held (BorrowAgreement.refl _ _) rights
  exact ⟨out, schedule, result_of c agreement (serial c.cpu c.boundary) (serial_reference c.cpu c.boundary), rights⟩

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {_base} c => scopeAt c.cpu
  accesses e := e.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound := fun _ => 938
  scheduled := fun {_base} c env events out => ScheduledPath c.cpu env.schedule 0 c.cpu events out
  costed := fun {_base} c env _ events out cost =>
    ScheduledPath c.cpu env.schedule 0 c.cpu events out ∧ cost = events.length
  samePublic a b := SamePublic a.cpu b.cpu

private theorem recorded {base : Addr} (c : Invocation base) {events : List (List Access)}
    (rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess (scopeAt c.cpu) (memoryEvent a)) :
    ∀ e ∈ events, ∀ access ∈ e.map memoryEvent, CallAccess (scopeAt c.cpu) access := by
  intro e he access ha
  obtain ⟨a, member, rfl⟩ := List.mem_map.mp ha
  exact rights e he a member

private theorem observation_count (s : CPU) : (observation s).length = 938 := by
  simp only [observation, Crypto.BlsFp2Add.RISCV64.observation, List.length_append, observations_length]
  decide +kernel

private theorem complete : specification.Complete := by
  intro base c env
  obtain ⟨out, path, result, rights⟩ := complete_call c env
  refine ⟨out, observation c.cpu, path, ?_, result, recorded c rights⟩
  change (observation c.cpu).length ≤ 938
  rw [observation_count]

private theorem timing : OwnedTiming specification := by
  intro base a b envA envB same _
  obtain ⟨outA, pathA, _, allowedA⟩ := complete_call a envA
  obtain ⟨outB, pathB, _, allowedB⟩ := complete_call b envB
  have agree := public_trace a.boundary b.boundary same
  rw [← agree] at pathB allowedB
  exact ⟨outA, outB, observation a.cpu, _, ⟨pathA, rfl⟩, ⟨pathB, rfl⟩,
    recorded a allowedA, recorded b allowedB⟩

structure SailEnvironment {base : Addr} (c : Invocation base) where
  legacy : c.Environment
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  placement : SailPlacement c.cpu (scopeAt c.cpu)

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

namespace bls_fp6_add

def requirements := sailTransfer.specification.requirements

theorem equal : Stateless.Equal requirements :=
  sailTransfer.equal complete timing (fun _ => ()) (fun h => h.1)

#print axioms equal
end bls_fp6_add
end Crypto.BlsFp6Add.RISCV64
