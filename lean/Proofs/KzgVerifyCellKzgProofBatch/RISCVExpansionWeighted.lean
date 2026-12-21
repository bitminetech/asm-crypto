import Proofs.KzgVerifyCellKzgProofBatch.RISCVExpansionRun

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

theorem Weighted.bank (r : Weighted j rom a xs log powers front body zero totals setup callLog t) :
    Clear.Bank l v p u t := by
  have b := r.previous.loop.done.bank
  have frame := r.result.frame.localFrame_eq b.room.ready r.result.body
  apply b.move (r.result.site.saved r.result.body)
  intro off small
  exact b.room.localWord frame off (by omega)

structure Expanded (j : Delivery image h outer) (rom : Rom) (a : Values)
    (xs log powers front body zero totals setup callLog domain : Events) (t : CPU) where
  middle : CPU
  weighted : Weighted j rom a xs log powers front body zero totals setup callLog middle
  run : Expansion.Run c middle domain t

variable (r : Expanded j rom a xs log powers front body zero totals setup callLog domain t)

include r

theorem Expanded.bound :
    (xs ++ log ++ powers ++ front ++ body ++ zero ++ totals ++ setup ++ callLog ++ domain).length ≤
      28 + j.budget + Powers.budget v.commitments.size +
      Combination.steps .proofs + instructionBound v.commitments.size +
      (Clear.budget p.keys.size + 1) + Sum.length v.commitments.size +
      Combination.steps .commitments + instructionBound a.points.size + Expansion.budget := by
  rw [List.length_append]
  exact Nat.add_le_add r.weighted.bound r.run.length

theorem Expanded.done :
    t.pc = c.base + 794#64 ∧ Clear.Bank l v p u t ∧
      Shifts.TableReady (l.work + 8) t.mem :=
  ⟨r.run.returned.1,r.run.result r.weighted.bank⟩

theorem Expanded.points :
    G1Fft.HasPoint t.mem (Linear.output .proofs l v) (a.term v .proofs) ∧
    G1Fft.HasPoint t.mem (Linear.output .commitments l v) (a.term v .commitments) := by
  have room := r.weighted.bank.room
  have frame := r.run.frame r.weighted.bank
  exact ⟨r.weighted.proofs.move (G1Fft.same_point (Linear.output_info .proofs room).valid
      rfl (frame.point room .proofs)),
    r.weighted.output.2.2.move (G1Fft.same_point (Linear.output_info .commitments room).valid
      rfl (frame.point room .commitments))⟩

theorem Expanded.column (i : Nat) (lt : i < 5) (held : j.Held (Columns.area l v i)) :
    Unchanged s.mem t.mem (Columns.area l v i) := by
  have prior := r.weighted.column i lt held
  have frame := (r.run.frame r.weighted.bank).column r.weighted.bank.room i (by omega)
  exact fun q hit => (frame q hit).trans (prior q hit)

theorem Expanded.power (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a)
    (i : Nat) (hi : i < a.powers.size) :
    BatchInverse.residue t.mem (Powers.cell l v i).base = FrInverse.encodeValue a.powers[i] := by
  have room := r.weighted.bank.room
  have bounds := Powers.location room (hi.trans_eq (Totals.batch ok).powers)
  have prior := r.weighted.result.frame.column room r.weighted.result.body 5 (by decide)
  have frame := (r.run.frame r.weighted.bank).column room 5 (by decide)
  refine Eq.trans (BatchInverse.scalar_same bounds.1 rfl ?_)
    (r.weighted.previous.loop.done.source.powers i hi)
  intro q hit
  have col := bounds.2.1 q hit
  exact (frame q col).trans (prior q col)

#print axioms Weighted.bank
#print axioms Expanded.bound
#print axioms Expanded.done
#print axioms Expanded.points
#print axioms Expanded.column
#print axioms Expanded.power
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge.Delivery
