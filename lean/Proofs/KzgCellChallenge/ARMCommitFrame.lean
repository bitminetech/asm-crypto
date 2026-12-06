import Proofs.KzgCellChallenge.ARMCommitReplay
import Proofs.KzgCellChallenge.ARMRecordGeometry

namespace Crypto.Kzg.CellChallenge.ARM64

open Arm64 (Reg State)
open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_subset)

def allCommitments {image : Image} {base : Word} (c : Invocation image base) : Region :=
  regionSlice (c.args.work (c.cpu.readReg64 .x2)) 72 (48 * c.args.commitments.size)

theorem commitment_frame {image : Image} {base : Word} {c : Invocation image base}
    {i : Nat} {s : State} (loop : CommitmentLoop c i s) (within : i < c.args.commitments.size)
    (p : Word) (outside : ¬(allCommitments c).Contains p) :
    (commitmentTurn s).mem.cells p = s.mem.cells p := by
  let guard := runDecoded (test .commitments) s
  have check := loop_test .commitments s
  have keep (r : Reg) : guard.readReg64 r = s.readReg64 r := by
    simp only [guard, Arm64.State.readReg64, check.2.2.1, check.2.2.2.1]
  have view : SharedView c guard := ⟨fun p => by rw [check.2.1]; exact loop.view.permissions p,
    fun p haveP => by rw [check.2.1]; exact loop.view.cells p haveP,
    fun p n allowed => by rw [check.2.1]; exact loop.view.readable p n allowed⟩
  let j : Fin c.args.commitments.size := ⟨i, within⟩
  have dest := (keep .x24).trans loop.cursor
  obtain ⟨rights, src⟩ := commitment_ready view ((keep .x20).trans loop.request) j ((keep .x25).trans loop.index) dest
  obtain ⟨_, _, keepCell⟩ := commitment_written view (commitment_effect guard rights) j src dest
  have fit : 72 + 48 * c.args.commitments.size ≤ (c.args.work (c.cpu.readReg64 .x2)).bytes := by
    change _ ≤ workExtent _ _
    unfold workExtent inputExtent
    omega
  have away : ¬(commitmentSlice c i).Contains p := fun hit =>
    outside (regionSlice_subset _ _ _ _ _ (work_valid c) (by change 72 ≤ 72 + 48 * i; omega)
      (by change 72 + 48 * i + 48 ≤ 72 + 48 * c.args.commitments.size; omega) fit p hit)
  exact (keepCell p away).trans (congrArg (fun m : Arm64.Memory => m.cells p) check.2.1)

theorem commitments_frame {image : Image} {base : Word} {c : Invocation image base}
    {s : State} (start : WorkspaceStart c s) (passes : Nat) (within : passes ≤ c.args.commitments.size)
    (p : Word) (outside : ¬(allCommitments c).Contains p) :
    (commitmentTurns passes s).mem.cells p = s.mem.cells p := by
  induction passes with
  | zero => rfl
  | succ n ih =>
    exact (commitment_frame (commitments_prefix start n (by omega)) (by omega) p outside).trans (ih (by omega))

end Crypto.Kzg.CellChallenge.ARM64
