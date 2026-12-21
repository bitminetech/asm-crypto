import Proofs.KzgVerifyCellKzgProofBatch.X86CommitmentOutside

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Validation
open Entrance
open Entrance.Blocks (Context ScreenPath NoOutput)
open Entrance.Rows (Counter Path)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)
open Crypto.X86_64 (Event)

variable {c : Context} {l : Layout} {v : Input} {s t u w z : Cpu} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof}

open Crypto.Baseline (Address)
open Crypto.BlsMillerLoop (Unchanged)
variable {xs reset : List Event} {j : Commitments.Journal}
    {cs : Cells.Log} {tr : Trace} {route : Route}

theorem Keys.outside (h : Keys c l v t xs j p s)
    (q : Address) (free : ¬(stack t).full.Contains q) (away : ¬(l.scratch v).Contains q) :
    (byteView s.mem).cells q = (byteView t.mem).cells q := by
  obtain ⟨_,start,run⟩ := h.ran
  exact (run.outside q free away).trans (start.state.args.outside q free)

theorem ParsedCells.outside (h : ParsedCells c l v t xs j p reset cs ys s)
    (a : Resources c l v t)
    (q : Address) (free : ¬(stack t).full.Contains q) (away : ¬(l.scratch v).Contains q) :
    (byteView s.mem).cells q = (byteView t.mem).cells q := by
  obtain ⟨_,keys,_,run⟩ := h.ran
  have resetEq := ((keys.restart a).changes keys.completed.state).1 q free
  exact (Cells.runOutside run q free away).trans (resetEq.trans (keys.outside q free away))

theorem Run.outside (h : Run c l v t tr route s) (a : Resources c l v t)
    (q : Address) (free : ¬(stack t).full.Contains q) (away : ¬(l.scratch v).Contains q) :
    (byteView s.mem).cells q = (byteView t.mem).cells q := by
  cases h with
  | early _ result =>
    exact result.2.2.2.2.1 q free
  | keys start run =>
    exact (run.outside q free away).trans (start.state.args.outside q free)
  | cells keys _ run =>
    have resetEq := ((keys.restart a).changes keys.completed.state).1 q free
    exact (Cells.runOutside run q free away).trans (resetEq.trans (keys.outside q free away))
  | proofs cells _ run =>
    have resetEq := ((cells.restart a).changes cells.completed.state).1 q free
    exact (Proofs.runOutside run q free away).trans (resetEq.trans (cells.outside a q free away))

theorem Run.unpublished (h : Run c l v t tr route s) (a : Resources c l v t) :
    Unchanged (byteView t.mem) (byteView s.mem) l.out := by
  have space := a.screen.entry.space
  exact fun q hit => h.outside a q (fun z => space.out q ⟨z,hit⟩)
    (fun z => space.valid.disjoint q ⟨z,hit⟩)

open Crypto.BlsG2Double.X86_64 (FeatureProfile)
variable [FeatureProfile]
variable {img : Crypto.Kzg.CellChallenge.X86_64.Image} {rom : Crypto.Kzg.G1Lincomb.X86_64.Rom}
    {outer : Crypto.Baseline.BorrowScope}

theorem Journey.unpublished {log} (h : Journey img rom outer c l v t log s)
    (d : Plan img rom outer c l v t) (err : s.regs.get .rax ≠ 0) :
    Unchanged (byteView t.mem) (byteView s.mem) l.out := by
  cases h with
  | early _ run => exact run.unpublished d.resources
  | reject _ run bad _ =>
    have mem := ((run.rejected bad).publish (d.restore run bad) d.resources.screen.entry).2
    rw [mem]
    exact run.unpublished d.resources
  | success _ _ done => exact absurd done.publish.value err

#print axioms Keys.outside
#print axioms ParsedCells.outside
#print axioms Run.outside
#print axioms Run.unpublished
#print axioms Journey.unpublished
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Validation
