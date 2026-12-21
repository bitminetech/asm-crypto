import Proofs.KzgVerifyCellKzgProofBatch.X86ScaleRun
set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge.Delivery
open Crypto.X86_64
open Blocks (Context)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof computeVerifyCellKzgProofBatchChallenge)
open Crypto.Reference.KzgCellIndices (indexValue)
open Crypto.Kzg.BatchImages (CellRoutine)
open X86 (Cpu)
open Crypto.Kzg.CellChallenge.X86_64 (Image)
open EthLib.Base.ByteOrder (toLE)
open Crypto.P256.ModAdd.X86_64 (readLimbs)

variable {c : Context} {l : Layout} {v : Input} {s u : Cpu} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof} {es : Array CellChallenge.Entry} {image : Image}
  {h : Invocation c l v u p ys ps es s} {outer : Crypto.Baseline.BorrowScope} {j : Delivery image h outer} {xs log : List Crypto.X86_64.Event} {out : Cpu}

open Crypto.Kzg.G1Lincomb.X86_64 (Rom Events)
open Crypto.BlsMillerLoop (Unchanged)
variable {rom : Rom} {a : Values} {powers front body zero : Events} {t w : Cpu}

open Combination (CommitmentPermit CommitmentsCombined)

open Crypto.Kzg.G1Lincomb.X86_64 (instructionBound)

variable {totals setup callLog domain : Events} {z : Cpu}

structure Scaled (j : Delivery image h outer) (rom : Rom) (a : Values)
    (xs log powers front body zero totals setup callLog domain shifts reset rows args resultLog weights : Events)
    (t : Cpu) where
  middle : Cpu
  previous : Evaluated j rom a xs log powers front body zero totals setup callLog domain shifts reset rows args resultLog middle
  run : Scale.Execution c l v p a ys.toArray u middle weights t

variable {shifts reset rows args resultLog weights : Events}

theorem Evaluated.start
    (r : Evaluated j rom a xs log powers front body zero totals setup callLog domain shifts reset rows args resultLog t)
    (installed : Blocks.Installed c t) (access : Scale.Grants c .init t) :
    Scale.Start c l v p a ys.toArray u t :=
  ⟨r.output.1,installed,r.bank,r.source,(r.result.site.returned r.result.body).2.2,access⟩

variable (r : Scaled j rom a xs log powers front body zero totals setup callLog domain shifts reset rows args resultLog weights t)
include r

theorem Scaled.bound :
    (xs ++ log ++ powers ++ front ++ body ++ zero ++ totals ++ setup ++ callLog ++ domain ++ shifts ++ reset ++ rows ++ args ++ resultLog ++ weights).length ≤
      19 + j.budget + Powers.budget v.commitments.size +
      Combination.steps .proofs + instructionBound v.commitments.size +
      (Clear.budget p.keys.size + 1) + Sum.length v.commitments.size +
      Combination.steps .commitments + instructionBound a.points.size + Expansion.budget + (1 + Shift.length v.commitments.size) +
      (Reset.budget + 1) + Integrate.loopCost c v.commitments.size +
      Combination.steps .interpolant + instructionBound 64 +
      (5 + Scale.loopCost v.commitments.size) := by
  rw [List.length_append]
  exact Nat.add_le_add r.previous.bound r.run.bound

theorem Scaled.column (i : Nat) (lt : i < 4) (held : j.Held (Columns.area l v i)) :
    Unchanged (byteView s.mem) (byteView t.mem) (Columns.area l v i) :=
  fun q hit => (r.run.column i (by omega) q hit).trans (r.previous.column i lt held q hit)

theorem Scaled.inputs (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a)
    (held : j.Held (Columns.area l v 3)) :
    Linear.Data .scaled l v a (byteView t.mem) :=
  Linear.scaledInputs r.run.done.bank.room ok h.path.done.data (r.column 3 (by decide) held)
    r.run.done.progress.complete

theorem Scaled.points :
    G1Fft.HasPoint (byteView t.mem) (Linear.output .proofs l v) (a.term v .proofs) ∧
    G1Fft.HasPoint (byteView t.mem) (Linear.output .commitments l v) (a.term v .commitments) ∧
    G1Fft.HasPoint (byteView t.mem) (Linear.output .interpolant l v) (a.term v .interpolant) := by
  have room := r.run.done.bank.room
  exact ⟨r.previous.points.1.move (G1Fft.same_point (Linear.output_info .proofs room).valid
      rfl (r.run.point .proofs)),
    r.previous.points.2.1.move (G1Fft.same_point (Linear.output_info .commitments room).valid
      rfl (r.run.point .commitments)),
    r.previous.points.2.2.move (G1Fft.same_point (Linear.output_info .interpolant room).valid
      rfl (r.run.point .interpolant))⟩

#print axioms Evaluated.start
#print axioms Scaled.bound
#print axioms Scaled.column
#print axioms Scaled.inputs
#print axioms Scaled.points
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge.Delivery
