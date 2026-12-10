import Proofs.BlsFpFromBytes.RISCVStandardGrants
import Proofs.Poly1305.RISCV64AeadSailSchedule
import Proofs.BlsFpFromBytes.RISCVStandardSail

namespace Crypto.BlsFpFromBytes.StandardRISCV64

open Crypto.BlsFpFromBytes.Standard
open Crypto.Baseline
open Crypto.RISCV64 (Addr Access CPU MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (Op Replay ScheduledExecution execute decodeChunk fragment_replay)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpCanonical.RISCV64 (permitted_after)
open Crypto.X25519.Add.RISCV64 (execute_append)
open LeanRV64D

abbrev EndState := CPU × Machine

def SailExecution {base : Addr} (c : Invocation base) (env : c.Environment)
    (seen : List (List Access)) (out : EndState) : Prop :=
  OpSchedule polyInstruction Op.width Op.step Op.accesses env.schedule 0 env.machine c.cpu seen out.2 out.1 ∧
    StateAgrees out.2 out.1 ∧ SystemRegistersAgree env.machine out.2

def rejectProgram := (beforeTest ++ [test]) ++ tail 10

set_option maxRecDepth 22000 in
set_option maxHeartbeats 5500000 in
theorem reject_replay {base : Addr} (c : Invocation base) (invalid : ¬c.valid) :
    ∃ events, Replay Crypto.BlsFpFromBytes.Standard.riscvInstructions base c.cpu rejectProgram events (rejection c.cpu) := by
  have entry : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using c.pc
  obtain ⟨before, front⟩ := fragment_replay decision_checked entry (c.image .parser)
    (c.code_grant .parser) (decision_grants c)
  rw [decided_effect] at front
  obtain ⟨still, exec⟩ := front.keeps_code (c.image .parser) (c.code_grant .parser)
  have start : (decided c.cpu).pc = base + BitVec.ofNat 64 664 := by rw [decision_pc, if_neg invalid]
  have grants := tail_grants c (decided c.cpu) 10 (decision_stack c.cpu) (by
    intro act allowed
    rw [← decided_effect]
    exact permitted_after _ _ _ allowed)
  obtain ⟨after, last⟩ := fragment_replay reject_checked start still exec grants
  exact ⟨before ++ after, front.append last⟩

set_option maxRecDepth 22000 in
set_option maxHeartbeats 5500000 in
theorem scheduled_reject {base : Addr} (c : Invocation base) (invalid : ¬c.valid) (env : c.Environment) :
    ∃ out events,
      Replay Crypto.BlsFpFromBytes.Standard.riscvInstructions base c.cpu rejectProgram events (rejection c.cpu) ∧
      SailExecution c env events out ∧ BorrowAgreement (scope base c.cpu).protected (rejection c.cpu) out.1 ∧
      (∀ e ∈ events, ∀ access ∈ e, CallAccess (scope base c.cpu) (memoryEvent access)) := by
  obtain ⟨events, run⟩ := reject_replay c invalid
  have allowed := run.borrowed_accesses c.permissionScope
  have owned (j : Nat) (inside : j < byteLength riscvInstructions) := c.image_held .parser j (by change j < byteLength riscvInstructions + 2; omega)
  obtain ⟨serial, schedule, agreement⟩ := run.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun e he item here => within_scope (allowed e he item here)) owned
  have place := schedule.placement (c.image .parser) (env.placement .parser) owned (env.executable .parser)
    (fun e he item here kind => data_window_of_scope (allowed e he item here) env.ram kind)
  obtain ⟨machine, actual, agrees, system⟩ := schedule.to_sail place wrapper_valid sail_certificate env.board env.initial
  exact ⟨(serial, machine), events, run, ⟨actual, agrees, system⟩, agreement, allowed⟩

theorem scheduled_reject_no_output_write {base : Addr} (c : Invocation base) (out : CPU)
    (agreement : BorrowAgreement (scope base c.cpu).protected (rejection c.cpu) out) :
    ∀ p, (outputRegion c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p := by
  intro p inside
  exact (agreement.memory p (.inr (.inl inside))).symm.trans (reject_no_output_write c p inside)

end Crypto.BlsFpFromBytes.StandardRISCV64
