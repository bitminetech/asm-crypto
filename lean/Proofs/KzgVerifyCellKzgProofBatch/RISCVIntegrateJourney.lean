import Proofs.KzgVerifyCellKzgProofBatch.RISCVResetPair
import Proofs.KzgVerifyCellKzgProofBatch.RISCVIntegrateLoop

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

structure Integrated (j : Delivery image h outer) (rom : Rom) (a : Values)
    (xs log powers front body zero totals setup callLog domain shifts reset rows : Events) (t : CPU) where
  middle : CPU
  cleared : Cleared j rom a xs log powers front body zero totals setup callLog domain shifts reset middle
  run : Integrate.Loop outer.protected c l v p a ys.toArray u middle rows t

variable {shifts reset rows : Events}
variable (r : Integrated j rom a xs log powers front body zero totals setup callLog domain shifts reset rows t)

include r

theorem Integrated.bound :
    (xs ++ log ++ powers ++ front ++ body ++ zero ++ totals ++ setup ++ callLog ++ domain ++ shifts ++ reset ++ rows).length ≤
      28 + j.budget + Powers.budget v.commitments.size +
      Combination.steps .proofs + instructionBound v.commitments.size +
      (Clear.budget p.keys.size + 1) + Sum.length v.commitments.size +
      Combination.steps .commitments + instructionBound a.points.size + Expansion.budget + (1 + Shift.length v.commitments.size) +
      (Reset.budget + 1) + Integrate.loopCost v.commitments.size := by
  rw [List.length_append]
  exact Nat.add_le_add r.cleared.bound r.run.bound

theorem Integrated.column (i : Nat) (lt : i < 4) (held : j.Held (Columns.area l v i)) :
    Unchanged s.mem t.mem (Columns.area l v i) :=
  fun q hit => (r.run.column i lt q hit).trans (r.cleared.column i (by omega) held q hit)

theorem Integrated.points :
    G1Fft.HasPoint t.mem (Linear.output .proofs l v) (a.term v .proofs) ∧
    G1Fft.HasPoint t.mem (Linear.output .commitments l v) (a.term v .commitments) := by
  have room := r.run.done.bank.room
  exact ⟨r.cleared.points.1.move (G1Fft.same_point (Linear.output_info .proofs room).valid
      rfl (r.run.point .proofs)),
    r.cleared.points.2.move (G1Fft.same_point (Linear.output_info .commitments room).valid
      rfl (r.run.point .commitments))⟩

#print axioms Integrated.bound
#print axioms Integrated.column
#print axioms Integrated.points
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge.Delivery
