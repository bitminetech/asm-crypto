import Proofs.KzgVerifyCellKzgProofBatch.X86CombinationEvaluatePair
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

variable {shifts reset rows args resultLog : Events}
variable (r : Evaluated j rom a xs log powers front body zero totals setup callLog domain shifts reset rows args resultLog t)
include r

theorem Evaluated.source :
    Accumulator.Source l v a ys.toArray v.commitments.size (byteView t.mem) := by
  have room := r.bank.room
  refine r.previous.run.done.source.move room (Nat.le_refl _) ?_ ?_ ?_
  · exact r.result.frame.column room r.result.body 5 (by decide)
  · exact r.result.frame.column room r.result.body 7 (by decide)
  · intro d ge lt
    omega

theorem Evaluated.pointFrame (k : Linear) (old : k.result + 144 ≤ Linear.interpolant.result) :
    Unchanged (byteView r.middle.mem) (byteView t.mem) (Linear.output k l v) := by
  have room := r.bank.room
  have valid := Linear.output_info k room
  have sep : (Linear.output k l v).Disjoint (Linear.output .interpolant l v) := by
    have space := room.space.valid.workspace room.ready.space
    apply space.separate
    all_goals have := space.space; simp only [Linear.result] at *; omega
  intro q hit
  exact r.result.frame.kept room r.result.body q
    (fun bad => room.space.scratch q ⟨bad,valid.inside q hit⟩)
    (fun bad => Linear.pool_result k room.space.valid room.ready q ⟨hit,bad⟩)
    (fun bad => sep q ⟨hit,bad⟩)

theorem Evaluated.points :
    G1Fft.HasPoint (byteView t.mem) (Linear.output .proofs l v) (a.term v .proofs) ∧
    G1Fft.HasPoint (byteView t.mem) (Linear.output .commitments l v) (a.term v .commitments) ∧
    G1Fft.HasPoint (byteView t.mem) (Linear.output .interpolant l v) (a.term v .interpolant) := by
  have room := r.bank.room
  exact ⟨r.previous.points.1.move (G1Fft.same_point (Linear.output_info .proofs room).valid
      rfl (r.pointFrame .proofs (by decide))),
    r.previous.points.2.move (G1Fft.same_point (Linear.output_info .commitments room).valid
      rfl (r.pointFrame .commitments (by decide))),r.output.2.2⟩

#print axioms Evaluated.source
#print axioms Evaluated.pointFrame
#print axioms Evaluated.points
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge.Delivery
