import Proofs.KzgVerifyCellKzgProofBatch.TotalSource
import Proofs.KzgVerifyCellKzgProofBatch.RISCVCombinationTotals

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

structure Weighted (j : Delivery image h outer) (rom : Rom) (a : Values)
    (xs log powers front body zero totals setup callLog : Events) (t : CPU) where
  middle : CPU
  previous : Accumulated j rom a xs log powers front body zero totals middle
  result : CommitmentsCombined c rom l v a u middle setup callLog t

variable {totals setup callLog : Events}

theorem Weighted.bound (r : Weighted j rom a xs log powers front body zero totals setup callLog t) :
    (xs ++ log ++ powers ++ front ++ body ++ zero ++ totals ++ setup ++ callLog).length ≤
      28 + j.budget + Powers.budget v.commitments.size +
      Combination.steps .proofs + instructionBound v.commitments.size +
      (Clear.budget p.keys.size + 1) + Sum.length v.commitments.size +
      Combination.steps .commitments + instructionBound a.points.size := by
  have first := r.previous.journey.bound
  have last : callLog.length ≤ instructionBound a.points.size := r.result.body.bound
  simp only [List.length_append] at first ⊢
  rw [r.previous.clear.length,r.previous.loop.steps,r.result.cost]
  omega

theorem Weighted.output (r : Weighted j rom a xs log powers front body zero totals setup callLog t) :
    t.pc = c.base + 756#64 ∧ t.reg 10 = 0 ∧
    G1Fft.HasPoint t.mem (Linear.output .commitments l v) (a.term v .commitments) :=
  ⟨(r.result.site.returned r.result.body).1,r.result.body.success,r.result.body.value⟩

theorem Weighted.proofs (r : Weighted j rom a xs log powers front body zero totals setup callLog t) :
    G1Fft.HasPoint t.mem (Linear.output .proofs l v) (a.term v .proofs) := by
  have room := r.previous.loop.done.bank.room
  have valid := Linear.output_info .proofs room
  have sep : (Linear.output .proofs l v).Disjoint (Linear.output .commitments l v) := by
    have space := room.space.valid.workspace room.ready.space
    apply space.separate
    · decide
    · have := space.space
      simp only [Linear.result]
      omega
  refine r.previous.loop.done.source.result.move (G1Fft.same_point valid.valid rfl ?_)
  intro q hit
  exact r.result.frame.kept room r.result.body q
    (fun bad => room.space.scratch q ⟨bad,valid.inside q hit⟩)
    (fun bad => Linear.pool_result .proofs room.space.valid room.ready q ⟨hit,bad⟩)
    (fun bad => sep q ⟨hit,bad⟩)

theorem Weighted.column (r : Weighted j rom a xs log powers front body zero totals setup callLog t)
    (i : Nat) (lt : i < 5) (held : j.Held (Columns.area l v i)) :
    Unchanged s.mem t.mem (Columns.area l v i) := by
  have before := r.previous.column i lt held
  have after := r.result.frame.column r.previous.loop.done.bank.room r.result.body i (by omega)
  exact fun q hit => (after q hit).trans (before q hit)

theorem Continue.paired {other : Crypto.Baseline.BorrowScope}
    {g : Invocation c l v w p ys ps es t} {right : Delivery image g other}
    (d : Continue j rom a) (e : Continue right rom a)
    (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a) (same : stack u = stack w) :
    ∃ xs log powers front body zero totals setup callLog m n,
      Nonempty (Weighted j rom a xs log powers front body zero totals setup callLog m) ∧
      Nonempty (Weighted right rom a xs log powers front body zero totals setup callLog n) := by
  obtain ⟨xs,log,powers,front,body,zero,totals,b,z,⟨left⟩,⟨rightRun⟩⟩ := d.accumulate e ok same
  obtain ⟨one⟩ := d.permit left
  obtain ⟨two⟩ := e.permit rightRun
  obtain ⟨setup,callLog,m,n,⟨run⟩,⟨otherRun⟩⟩ :=
    one.pair two left.loop.done rightRun.loop.done ok same
      (left.inputs ok (d.held 2 (by decide))) (rightRun.inputs ok (e.held 2 (by decide)))
  exact ⟨xs,log,powers,front,body,zero,totals,setup,callLog,m,n,
    ⟨⟨b,left,run⟩⟩,⟨⟨z,rightRun,otherRun⟩⟩⟩

#print axioms Weighted.bound
#print axioms Weighted.output
#print axioms Weighted.proofs
#print axioms Weighted.column
#print axioms Continue.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge.Delivery
