import Proofs.KzgVerifyCellKzgProofBatch.InterpolationState
import Proofs.KzgVerifyCellKzgProofBatch.RISCVResetRun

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

structure Cleared (j : Delivery image h outer) (rom : Rom) (a : Values)
    (xs log powers front body zero totals setup callLog domain shifts reset : Events) (t : CPU) where
  middle : CPU
  shifted : Shifted j rom a xs log powers front body zero totals setup callLog domain shifts middle
  run : Reset.Execution c l v p u middle reset t

variable {shifts reset : Events}
variable (r : Cleared j rom a xs log powers front body zero totals setup callLog domain shifts reset t)

include r

theorem Cleared.bound :
    (xs ++ log ++ powers ++ front ++ body ++ zero ++ totals ++ setup ++ callLog ++ domain ++ shifts ++ reset).length ≤
      28 + j.budget + Powers.budget v.commitments.size +
      Combination.steps .proofs + instructionBound v.commitments.size +
      (Clear.budget p.keys.size + 1) + Sum.length v.commitments.size +
      Combination.steps .commitments + instructionBound a.points.size + Expansion.budget + (1 + Shift.length v.commitments.size) +
      (Reset.budget + 1) := by
  rw [List.length_append,r.run.length]
  exact Nat.add_le_add r.shifted.bound (Nat.le_refl _)

theorem Cleared.column (i : Nat) (lt : i < 5) (held : j.Held (Columns.area l v i)) :
    Unchanged s.mem t.mem (Columns.area l v i) :=
  fun q hit => (r.run.column i (by omega) q hit).trans (r.shifted.column i lt held q hit)

theorem Cleared.progress (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a)
    (held : j.Held (Columns.area l v 4)) :
    Accumulator.Progress l v a ys.toArray 0 t.mem := by
  have room := r.run.done.bank.room
  have b := Accumulator.batch ok
  refine Accumulator.Source.progress ?_ r.run.done.zero
  refine Accumulator.Source.start room b ?_ ?_ h.path.done.data.cells.stored (r.column 4 (by decide) held)
  · intro i hi
    have bounds := Powers.location room (hi.trans_eq b.powers)
    refine Eq.trans (BatchInverse.scalar_same bounds.1 rfl ?_) (r.shifted.power ok i hi)
    exact fun q hit => r.run.column 5 (by decide) q (bounds.2.1 q hit)
  · intro i hi
    have bounds := Shifts.location room (hi.trans_eq b.shifts)
    refine Eq.trans (BatchInverse.scalar_same bounds.1 rfl ?_) (r.shifted.shift i hi)
    exact fun q hit => r.run.column 7 (by decide) q (bounds.2 q hit)

theorem Cleared.points :
    G1Fft.HasPoint t.mem (Linear.output .proofs l v) (a.term v .proofs) ∧
    G1Fft.HasPoint t.mem (Linear.output .commitments l v) (a.term v .commitments) := by
  have room := r.run.done.bank.room
  exact ⟨r.shifted.points.1.move (G1Fft.same_point (Linear.output_info .proofs room).valid
      rfl (r.run.point .proofs)),
    r.shifted.points.2.move (G1Fft.same_point (Linear.output_info .commitments room).valid
      rfl (r.run.point .commitments))⟩

#print axioms Cleared.bound
#print axioms Cleared.column
#print axioms Cleared.progress
#print axioms Cleared.points
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge.Delivery
