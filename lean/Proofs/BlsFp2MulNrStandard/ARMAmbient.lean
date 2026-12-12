import Proofs.BlsFp2MulNrStandard.ARMRun
import Proofs.BlsFp12Mul.ARMViewReplay

namespace Crypto.BlsFp2MulNrStandard.ARM64

open Arm64
open Crypto.Baseline Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.BlsFp12Mul.ARM64
  (view view_mem view_reg view_scoped code_view restrict_byte_read restrict_byte_write restore_linked_path)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

noncomputable def clipped {base : Word} (c : Call base) : Call base :=
  { c with
    cpu := view (scope base c.cpu) c.cpu
    wrapperLoaded := code_view c.wrapperLoaded (fun i valid =>
      .inl (.inl (caller_region_contains_offset _ c.wrapperExtent i valid)))
    scalarLoaded := fun hi => by
      cases hi
      · exact code_view (c.scalarLoaded false) (fun i valid =>
          .inl (.inr (.inl ⟨false, caller_region_contains_offset _ (c.scalarExtent false) i valid⟩)))
      · exact code_view (c.scalarLoaded true) (fun i valid =>
          .inl (.inr (.inl ⟨true, caller_region_contains_offset _ (c.scalarExtent true) i valid⟩)))
    readLeft := fun p present => restrict_byte_read (.inl (.inr (.inr (.inr (.inl present)))))
      (c.readLeft p present)
    readRight := fun p present => restrict_byte_read (.inl (.inr (.inr (.inr (.inr present)))))
      (c.readRight p present)
    readPool := fun hi p present => restrict_byte_read (.inl (.inr (.inr (.inl ⟨hi, present⟩))))
      (c.readPool hi p present)
    readFrame := fun p present => restrict_byte_read (.inr (.inl present)) (c.readFrame p present)
    writeFrame := fun p present => restrict_byte_write (.inl present) (c.writeFrame p present)
    writeOut := fun p present => restrict_byte_write (.inr present) (c.writeOut p present)
    modulusMatches := fun hi => by
      simpa only [view_mem, readWords, restricted_read64] using c.modulusMatches hi
    canonicalLeft := fun hi => by
      simpa only [view_mem, readWords, restricted_read64] using c.canonicalLeft hi
    canonicalRight := fun hi => by
      simpa only [view_mem, readWords, restricted_read64] using c.canonicalRight hi }

def Call.Environment {base : Word} (c : Call base) := BorrowEnvironment (scope base c.cpu) (fun _ => True)

theorem ambient_path {base : Word} (c : Call base) (env : c.Environment) :
    ∃ r : Routes (clipped c), ∃ serial out,
      LinkedExecution (program base) c.cpu r.observations serial ∧
      LinkedSchedule (program base) env 0 c.cpu r.observations out ∧
      CPUProjection (finish base (clipped c).cpu) = CPUProjection out ∧
      SameCellsOn (scope base c.cpu).protected (finish base (clipped c).cpu).mem
        (view (scope base c.cpu) out).mem ∧
      (∀ p, ¬ (scope base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p) ∧
      (∀ p, (scope base c.cpu).protected p → ¬ (scope base c.cpu).exclusive p →
        out.mem.cells p = c.cpu.mem.cells p) ∧
      ∀ event ∈ r.observations, CallAccess (scope base c.cpu) (observedAccessEvent event) := by
  obtain ⟨r, replay⟩ := run (clipped c)
  have access := replay.borrowed_accesses (view_scoped (scope base c.cpu) c.cpu.mem)
  obtain ⟨serial, actual, projection, outside⟩ := restore_linked_path replay c.cpu rfl
  obtain ⟨out, schedule, state, cells⟩ :=
    actual.scheduled_owned env access 0 c.cpu rfl (fun _ _ => rfl)
  refine ⟨r, serial, out, actual, schedule, ?_, ?_, outside, ?_, access⟩
  · rw [projection]
    exact state
  · intro p own
    rw [projection, view_mem, view_mem]
    simp only [Crypto.BlsFp6Mul.RISCV64.restrictMem]
    rw [cells p own]
  · exact fun p own away => (cells p own).symm.trans (outside p away)

end Crypto.BlsFp2MulNrStandard.ARM64
