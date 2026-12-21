import Proofs.KzgVerifyCellKzgProofBatch.RISCVShiftInputs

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

structure Shifted (j : Delivery image h outer) (rom : Rom) (a : Values)
    (xs log powers front body zero totals setup callLog domain shifts : Events) (t : CPU) where
  middle : CPU
  expanded : Expanded j rom a xs log powers front body zero totals setup callLog domain middle
  run : Shift.Run c l v p a u middle shifts t

variable {shifts : Events}
variable (r : Shifted j rom a xs log powers front body zero totals setup callLog domain shifts t)

include r

theorem Shifted.bound :
    (xs ++ log ++ powers ++ front ++ body ++ zero ++ totals ++ setup ++ callLog ++ domain ++ shifts).length ≤
      28 + j.budget + Powers.budget v.commitments.size +
      Combination.steps .proofs + instructionBound v.commitments.size +
      (Clear.budget p.keys.size + 1) + Sum.length v.commitments.size +
      Combination.steps .commitments + instructionBound a.points.size + Expansion.budget + (1 + Shift.length v.commitments.size) := by
  rw [List.length_append,r.run.steps]
  exact Nat.add_le_add r.expanded.bound (Nat.le_refl _)

theorem Shifted.frame (i : Nat) (lt : i < 7) :
    Unchanged r.middle.mem t.mem (Columns.area l v i) := by
  have room := r.run.done.bank.room
  exact fun q hit => r.run.outside q (fun bad =>
    Columns.separate room.space.valid room.ready lt (by decide) q ⟨hit,bad⟩)

theorem Shifted.column (i : Nat) (lt : i < 5) (held : j.Held (Columns.area l v i)) :
    Unchanged s.mem t.mem (Columns.area l v i) :=
  fun q hit => (r.frame i (by omega) q hit).trans (r.expanded.column i lt held q hit)

theorem Shifted.pointFrame (k : Linear) : Unchanged r.middle.mem t.mem (Linear.output k l v) := by
  have room := r.run.done.bank.room
  exact fun q hit => r.run.outside q (fun bad =>
    (Linear.prior k room (i := 7) (by decide)).2 q ⟨bad,hit⟩)

theorem Shifted.points :
    G1Fft.HasPoint t.mem (Linear.output .proofs l v) (a.term v .proofs) ∧
    G1Fft.HasPoint t.mem (Linear.output .commitments l v) (a.term v .commitments) := by
  have room := r.run.done.bank.room
  exact ⟨r.expanded.points.1.move (G1Fft.same_point (Linear.output_info .proofs room).valid
      rfl (r.pointFrame .proofs)),
    r.expanded.points.2.move (G1Fft.same_point (Linear.output_info .commitments room).valid
      rfl (r.pointFrame .commitments))⟩

theorem Shifted.power (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a)
    (i : Nat) (hi : i < a.powers.size) :
    BatchInverse.residue t.mem (Powers.cell l v i).base = FrInverse.encodeValue a.powers[i] := by
  have bounds := Powers.location r.run.done.bank.room (hi.trans_eq (Totals.batch ok).powers)
  refine Eq.trans (BatchInverse.scalar_same bounds.1 rfl ?_) (r.expanded.power ok i hi)
  exact fun q hit => r.frame 5 (by decide) q (bounds.2.1 q hit)

theorem Shifted.shift (i : Nat) (hi : i < a.shifts.size) :
    BatchInverse.residue t.mem (Shifts.cell l v i).base = FrInverse.encodeValue a.shifts[i] :=
  r.run.done.progress.complete i hi

#print axioms Shifted.bound
#print axioms Shifted.frame
#print axioms Shifted.column
#print axioms Shifted.pointFrame
#print axioms Shifted.points
#print axioms Shifted.power
#print axioms Shifted.shift
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge.Delivery
