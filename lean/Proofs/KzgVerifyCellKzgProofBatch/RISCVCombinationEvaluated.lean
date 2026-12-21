import Proofs.KzgVerifyCellKzgProofBatch.RISCVCombinationMaterial
set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge.Delivery
open Blocks (Context)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof computeVerifyCellKzgProofBatchChallenge)
open Crypto.Reference.KzgCellIndices (indexValue)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.RISCV64 (CPU)
open Crypto.Kzg.CellChallenge.RISCV64 (Image)
open EthLib.Base.ByteOrder (toLE)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.FrFromDigest.RISCV64 (encode)

variable {c : Context} {l : Layout} {v : Input} {s u : CPU} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof} {es : Array CellChallenge.Entry} {image : Image}
  {h : Invocation c l v u p ys ps es s} {outer : Crypto.Baseline.BorrowScope} {j : Delivery image h outer} {xs log : List (List Crypto.RISCV64.Access)} {out : (CPU × Crypto.RISCV64.SailPort.Machine)}

open Crypto.Kzg.G1Lincomb.RISCV64 (Rom Events)
open Crypto.BlsMillerLoop (Unchanged)
variable {rom : Rom} {a : Values} {powers front body zero : Events} {t w : CPU}

open Combination (CommitmentPermit CommitmentsCombined)

open Crypto.Kzg.G1Lincomb.RISCV64 (instructionBound)

variable {totals setup callLog domain : Events} {z : CPU}

structure Evaluated (j : Delivery image h outer) (rom : Rom) (a : Values)
    (xs log powers front body zero totals setup callLog domain shifts reset rows args resultLog : Events)
    (t : CPU) where
  middle : CPU
  previous : Integrated j rom a xs log powers front body zero totals setup callLog domain shifts reset rows middle
  result : Combination.InterpolantCombined c rom l v a u middle args resultLog t

variable {shifts reset rows args resultLog : Events}
variable (r : Evaluated j rom a xs log powers front body zero totals setup callLog domain shifts reset rows args resultLog t)
include r

theorem Evaluated.bound :
    (xs ++ log ++ powers ++ front ++ body ++ zero ++ totals ++ setup ++ callLog ++ domain ++ shifts ++ reset ++ rows ++ args ++ resultLog).length ≤
      28 + j.budget + Powers.budget v.commitments.size +
      Combination.steps .proofs + instructionBound v.commitments.size +
      (Clear.budget p.keys.size + 1) + Sum.length v.commitments.size +
      Combination.steps .commitments + instructionBound a.points.size + Expansion.budget + (1 + Shift.length v.commitments.size) +
      (Reset.budget + 1) + Integrate.loopCost v.commitments.size +
      Combination.steps .interpolant + instructionBound 64 := by
  rw [List.length_append,List.length_append,r.result.cost]
  exact Nat.add_le_add (Nat.add_le_add_right r.previous.bound _) r.result.body.bound

theorem Evaluated.output :
    t.pc = c.base + 1028#64 ∧ t.reg 10 = 0 ∧
    G1Fft.HasPoint t.mem (Linear.output .interpolant l v) (a.term v .interpolant) :=
  ⟨(r.result.site.returned r.result.body).1,r.result.body.success,r.result.body.value⟩

theorem Evaluated.bank :
    Clear.Bank l v p u t := by
  have b := r.previous.run.done.bank
  have frame := r.result.frame.localFrame_eq b.room.ready r.result.body
  apply b.move (r.result.site.saved r.result.body)
  intro off small
  exact b.room.localWord frame off (by omega)

theorem Evaluated.column
    (i : Nat) (lt : i < 4) (held : j.Held (Columns.area l v i)) :
    Unchanged s.mem t.mem (Columns.area l v i) := by
  have before := r.previous.column i lt held
  have after := r.result.frame.column r.previous.run.done.bank.room r.result.body i (by omega)
  exact fun q hit => (after q hit).trans (before q hit)

#print axioms Evaluated.bound
#print axioms Evaluated.output
#print axioms Evaluated.bank
#print axioms Evaluated.column
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge.Delivery
