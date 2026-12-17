import Proofs.KzgComputeCellsAndKzgProofs.ARMFirst
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

open Arm64 (State)
open Crypto.Kzg.Domain.Qualified.ARM64 (schedule_readable schedule_writable schedule_permissions)
open Crypto.Baseline
open Crypto.ARM64.Imported (BorrowEnvironment CPUProjection InstructionObservation SameCellsOn
  observedAccessEvent projection_read64 caller_region_contains_offset caller_region_write)
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_scope restricted_read64)
open Crypto.BlsFp12Mul.ARM64 (view code_view restrict_byte_write restore_linked_path)
open Crypto.HMACSHA256.ARM64 (savedRegister decodedEvents)

open Crypto.Kzg.FrPow.ARM64 (SaveGrants)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_canRead)
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read)
set_option maxHeartbeats 900000


abbrev Trace := List InstructionObservation
abbrev Environment (rom : Crypto.Baseline.Region → Prop) (base : Word) (s : State) (size : Nat) :=
  BorrowEnvironment (scope rom base s size) (fun _ => True)
def Allowed (rom : Crypto.Baseline.Region → Prop) (base : Word) (s : State) (size : Nat) (es : Trace) :=
  ∀ e ∈ es, CallAccess (scope rom base s size) (observedAccessEvent e)
theorem project {u v : State} (same : Crypto.ARM64.Imported.CPUProjection u =
    Crypto.ARM64.Imported.CPUProjection v) :
    v.pc = u.pc ∧ v.sp = u.sp ∧ v.status = u.status ∧
      ∀ r, v.readReg64 r = u.readReg64 r := by
  refine ⟨(congrArg State.pc same).symm,(congrArg State.sp same).symm,
    (congrArg State.status same).symm,?_⟩
  intro r
  simpa only [projection_read64] using (congrArg (·.readReg64 r) same).symm

structure Step {base : Word} {s : State} {size : Nat} (env : Environment rom base s size)
    (tick : Nat) (u : State) (events : List InstructionObservation) (out : State) : Prop where
  path : LinkedSchedule (imageAt base) env tick u events out
  access : Allowed rom base s size events


variable {base : Word} {s u v out : State} {size tick : Nat} {obs : Trace}
theorem move (env : Environment rom base s size) (tick : Nat)
    (path : LinkedExecution (imageAt base) u obs v) (rights : Allowed rom base s size obs) :
    ∃ out, Step env tick u obs out ∧ CPUProjection v = CPUProjection out ∧
      SameCellsOn (scope rom base s size).protected v.mem out.mem := by
  obtain ⟨out,run,proj,cells⟩ := path.scheduled_owned env rights tick u rfl (fun _ _ => rfl)
  exact ⟨out,⟨run,rights⟩,proj,cells⟩

end Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64
