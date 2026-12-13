import Proofs.Ed25519Verify.ARM64Prelude

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Ed25519.Sign.ARM64 (Schedule liftCallAccess)
open Crypto.BlsFp12Mul.ARM64 (view view_scoped restore_linked_path)

/-- Carry the narrowed authority used in a local proof back to the original caller memory. -/
theorem schedule_narrow {scope child : BorrowScope} {base : BitVec 64} {s viewEnd : State}
    {events : List InstructionObservation}
    (run : LinkedExecution (rootImage base) (view child s) events viewEnd)
    (included : ∀ p, child.protected p → scope.protected p)
    (exclusive : ∀ p, child.exclusive p → scope.exclusive p)
    (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat) :
    ∃ out serial, (∀ fpcr, Schedule env tick ⟨s, fpcr⟩ events ⟨out, fpcr⟩) ∧
      LinkedExecution (rootImage base) s events serial ∧
      viewEnd = view child serial ∧ CPUProjection viewEnd = CPUProjection out ∧
      SameCellsOn scope.protected serial.mem out.mem ∧
      (∀ p, ¬child.exclusive p → serial.mem.cells p = s.mem.cells p) ∧
      (∀ p, scope.protected p → ¬child.exclusive p → out.mem.cells p = s.mem.cells p) := by
  have access := run.borrowed_accesses (view_scoped child s.mem)
  have owned (e : InstructionObservation) (seen : e ∈ events) :=
    liftCallAccess included exclusive (access e seen)
  obtain ⟨serial, path, endpoint, keeps⟩ := restore_linked_path run s rfl
  obtain ⟨out, scheduled, registers, bytes⟩ := path.scheduled_owned env owned tick s rfl (fun _ _ => rfl)
  have viewCPU : CPUProjection (view child serial) = CPUProjection serial := by cases serial; rfl
  exact ⟨out, serial, fun fpcr => Schedule.ofLocal scheduled owned fpcr, path, endpoint,
    (congrArg CPUProjection endpoint).trans (viewCPU.trans registers), bytes, keeps,
    fun p held outside => (bytes p held).symm.trans (keeps p outside)⟩

end Crypto.Ed25519.Verify.ARM64
