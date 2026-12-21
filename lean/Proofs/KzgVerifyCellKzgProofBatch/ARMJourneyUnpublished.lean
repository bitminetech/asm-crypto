import Proofs.KzgVerifyCellKzgProofBatch.ARMCommitmentOutside

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Validation
open Entrance
open Entrance.Blocks (Context ScreenPath NoOutput Path)
open Entrance.Rows (Counter)
open Arm64 (State)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.HMACSHA256.ARM64 (frameMem)

variable {c : Context} {l : Layout} {v : Input} {s t u w z : State} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof}

open Crypto.Baseline (Address)
open Crypto.BlsMillerLoop (Unchanged)
variable {xs reset : List InstructionObservation} {j : Commitments.Journal}
    {cs : Cells.Log} {tr : Trace} {route : Route}

theorem Keys.outside (h : Keys c l v t xs j p s)
    (q : Address) (free : ¬(stack t).full.Contains q) (away : ¬(l.scratch v).Contains q) :
    s.mem.cells q = t.mem.cells q := by
  obtain ⟨_,start,run⟩ := h.ran
  exact (run.outside q free away).trans (start.state.args.outside q free)

theorem ParsedCells.outside (h : ParsedCells c l v t xs j p reset cs ys s)
    (q : Address) (free : ¬(stack t).full.Contains q) (away : ¬(l.scratch v).Contains q) :
    s.mem.cells q = t.mem.cells q := by
  obtain ⟨_,keys,_,run⟩ := h.ran
  have resetEq := (keys.restart.changes keys.completed.state).1 q free
  exact (Cells.runOutside run q free away).trans (resetEq.trans (keys.outside q free away))

theorem Run.outside (h : Run c l v t tr route s) (a : Resources c l v t)
    (q : Address) (free : ¬(stack t).full.Contains q) (away : ¬(l.scratch v).Contains q) :
    s.mem.cells q = t.mem.cells q := by
  cases h with
  | early _ result =>
    rw [result.2.2.2.2.1]
    exact saved a.screen.entry.space.room q free
  | keys start run =>
    exact (run.outside q free away).trans (start.state.args.outside q free)
  | cells keys _ run =>
    have resetEq := (keys.restart.changes keys.completed.state).1 q free
    exact (Cells.runOutside run q free away).trans (resetEq.trans (keys.outside q free away))
  | proofs cells _ run =>
    have resetEq := (cells.restart.changes cells.completed.state).1 q free
    exact (Proofs.runOutside run q free away).trans (resetEq.trans (cells.outside q free away))

theorem Run.unpublished (h : Run c l v t tr route s) (a : Resources c l v t) :
    Unchanged t.mem s.mem l.out := by
  have space := a.screen.entry.space
  exact fun q hit => h.outside a q (fun z => space.out q ⟨z,hit⟩)
    (fun z => space.valid.disjoint q ⟨z,hit⟩)


variable {img : Crypto.Kzg.CellChallenge.ARM64.Image} {rom : Crypto.Kzg.G1Lincomb.ARM64.Rom}
    {outer : Crypto.Baseline.BorrowScope}

theorem Journey.unpublished {log} (h : Journey img rom outer c l v t log s)
    (d : Plan img rom outer c l v t) (err : s.readReg64 .x0 ≠ 0) :
    Unchanged t.mem s.mem l.out := by
  cases h with
  | early _ run => exact run.unpublished d.resources
  | reject _ run bad _ =>
    have mem := ((run.rejected bad).publish (d.restore run bad)).2
    rw [mem]
    exact run.unpublished d.resources
  | success _ _ done => exact absurd done.publish.value err

#print axioms Keys.outside
#print axioms ParsedCells.outside
#print axioms Run.outside
#print axioms Run.unpublished
#print axioms Journey.unpublished
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Validation
