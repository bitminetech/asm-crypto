import Proofs.KzgVerifyCellKzgProofBatch.RISCVScalePlan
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

structure Terms (j : Delivery image h outer) (rom : Rom) (a : Values)
    (xs log powers front body zero totals setup callLog domain shifts reset rows args resultLog weights layout final : Events) (t : CPU) where
  middle : CPU
  previous : Scaled j rom a xs log powers front body zero totals setup callLog domain shifts reset rows args resultLog weights middle
  result : Combination.ScaledCombined c rom l v a u middle layout final t

theorem ScalePlan.finish {other : Crypto.Baseline.BorrowScope}
    {g : Invocation c l v w p ys ps es t} {right : Delivery image g other}
    (d : ScalePlan j rom a) (e : ScalePlan right rom a)
    (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a) (same : stack u = stack w) :
    ∃ xs log powers front body zero totals setup callLog domain shifts reset rows args resultLog weights layout final m n,
      Nonempty (Terms j rom a xs log powers front body zero totals setup callLog domain shifts reset rows args resultLog weights layout final m) ∧
      Nonempty (Terms right rom a xs log powers front body zero totals setup callLog domain shifts reset rows args resultLog weights layout final n) := by
  obtain ⟨xs,log,powers,front,body,zero,totals,setup,callLog,domain,shifts,reset,rows,args,resultLog,weights,b,z,
      ⟨left⟩,⟨otherRun⟩⟩ := d.paired e ok same
  obtain ⟨one⟩ := d.combine left
  obtain ⟨two⟩ := e.combine otherRun
  obtain ⟨layout,final,m,n,⟨L⟩,⟨R⟩⟩ := one.pair two left.run.done otherRun.run.done ok same
    (left.inputs ok d.held) (otherRun.inputs ok e.held)
  exact ⟨xs,log,powers,front,body,zero,totals,setup,callLog,domain,shifts,reset,rows,args,resultLog,weights,layout,final,m,n,
    ⟨⟨b,left,L⟩⟩,⟨⟨z,otherRun,R⟩⟩⟩

variable {shifts reset rows args resultLog weights layout final : Events}
variable (r : Terms j rom a xs log powers front body zero totals setup callLog domain shifts reset rows args resultLog weights layout final t)
include r

theorem Terms.bound :
    (xs ++ log ++ powers ++ front ++ body ++ zero ++ totals ++ setup ++ callLog ++ domain ++ shifts ++ reset ++ rows ++ args ++ resultLog ++ weights ++ layout ++ final).length ≤
      28 + j.budget + Powers.budget v.commitments.size +
      Combination.steps .proofs + instructionBound v.commitments.size +
      (Clear.budget p.keys.size + 1) + Sum.length v.commitments.size +
      Combination.steps .commitments + instructionBound a.points.size + Expansion.budget + (1 + Shift.length v.commitments.size) +
      (Reset.budget + 1) + Integrate.loopCost v.commitments.size +
      Combination.steps .interpolant + instructionBound 64 +
      (9 + Scale.loopCost v.commitments.size) +
      Combination.steps .scaled + instructionBound v.commitments.size := by
  rw [List.length_append,List.length_append,r.result.cost]
  exact Nat.add_le_add (Nat.add_le_add_right r.previous.bound _) r.result.body.bound

theorem Terms.output :
    t.pc = c.base + 1134#64 ∧ t.reg 10 = 0 ∧
    G1Fft.HasPoint t.mem (Linear.output .scaled l v) (a.term v .scaled) :=
  ⟨(r.result.site.returned r.result.body).1,r.result.body.success,r.result.body.value⟩

theorem Terms.bank :
    Clear.Bank l v p u t := by
  have b := r.previous.run.done.bank
  have frame := r.result.frame.localFrame_eq b.room.ready r.result.body
  apply b.move (r.result.site.saved r.result.body)
  intro off small
  exact b.room.localWord frame off (by omega)

#print axioms ScalePlan.finish
#print axioms Terms.bound
#print axioms Terms.output
#print axioms Terms.bank
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge.Delivery
