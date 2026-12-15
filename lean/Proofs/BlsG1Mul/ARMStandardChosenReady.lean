import Proofs.BlsG1Mul.ARMStandardChosen
import Proofs.BlsG1Mul.ARMChosenMemory
import Proofs.BlsG1Mul.ARMChosenPoint
import Proofs.BlsG1Mul.ARMStandardCodePreserve
import Proofs.BlsG1Mul.ARMStandardWorkspacePreserve
import Proofs.BlsG1Add.ARMStandardSelectorComplete

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Baseline
open Crypto.BlsG1Double (pointValue)
open Crypto.BlsFp12Conjugate (slice_inside slices_disjoint)

theorem chosen_ready {base : BitVec 64} {s : State} (i : Fin 256)
    (pc : s.pc = base + 236#64) (loaded : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (counter : s.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (read : s.mem.canRead (scalarAddr s i) 8 = true)
    (access : ∀ j, j < 18 →
      s.mem.canRead (s.sp + 144#64 + offset j) 8 = true ∧
      s.mem.canRead (s.readReg64 .x20 + offset j) 8 = true ∧
      s.mem.canWrite (s.sp + 144#64 + offset j) 8 = true)
    (apart : SourceApart (s.sp + 144#64) (s.readReg64 .x20))
    (work : Workspace s) (doubleCode : DoubleCode base s) (addCode : AddCode base s) :
    LinkedExecution base s (chosenEvents s) (chosen s) ∧ Selection s (chosen s) i ∧
      pointValue (chosen s).mem s.sp = pointValue s.mem s.sp ∧
      pointValue (chosen s).mem (s.sp+288#64) = pointValue s.mem (s.sp+288#64) ∧
      pointValue (chosen s).mem (s.sp+144#64) =
        (if scalarBit s i then pointValue s.mem (s.readReg64 .x20) else pointValue s.mem (s.sp+144#64)) ∧
      Workspace (chosen s) ∧ DoubleCode base (chosen s) ∧ AddCode base (chosen s) ∧
      ∀ p, ¬(activeStack s).Contains p → (chosen s).mem.cells p = s.mem.cells p := by
  obtain ⟨path, sel⟩ := choose_replay i pc loaded live counter read access apart
  have shape := workspace_regions s work.valid
  have outside (p : BitVec 64) (away : ¬(activeStack s).Contains p) :
      (chosen s).mem.cells p = s.mem.cells p := by
    apply chosen_frame s i counter read access apart shape.2.1 p
    intro hit
    apply away
    change (selectedRegion s).Contains p at hit
    rw [selected_slice] at hit
    exact slice_inside _ _ _ work.valid (by change _ ≤ 1856; decide) (by decide) p hit
  have disjoint : (accRegion s).Disjoint (selectedRegion s) := by
    rw [acc_slice, selected_slice]
    exact slices_disjoint _ _ _ _ _ work.valid (by decide) (by change _ ≤ 1856; decide) (by decide) (by decide)
  have acc : pointValue (chosen s).mem s.sp = pointValue s.mem s.sp := by
    apply Crypto.BlsG1Add.Standard.ARM64.point_agrees _ _ _ shape.1
    intro p hit
    exact chosen_frame s i counter read access apart shape.2.1 p (fun saved => disjoint p ⟨hit,saved⟩)
  have temp : pointValue (chosen s).mem (s.sp+288#64) = pointValue s.mem (s.sp+288#64) := by
    apply Crypto.BlsG1Add.Standard.ARM64.point_agrees _ _ _ shape.2.2.1
    intro p hit
    exact chosen_frame s i counter read access apart shape.2.1 p
      (fun selected => shape.2.2.2.2.2.1 p ⟨selected,hit⟩)
  exact ⟨path, sel, acc, temp, selection_point s _ i sel, work.after path sel.stack,
    double_code_after path sel.stack outside doubleCode, add_code_after path sel.stack outside addCode, outside⟩

#print axioms chosen_ready
end Crypto.BlsG1Mul.ARM64.Standard
