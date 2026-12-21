import Proofs.KzgVerifyCellKzgProofBatch.RISCVIntegrateJourney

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


structure IntegratePlan (j : Delivery image h outer) (rom : Rom) (a : Values) : Prop where
  start : ResetPlan j rom a
  resources : ∀ {xs log powers front body zero totals setup callLog domain shifts reset t},
    Cleared j rom a xs log powers front body zero totals setup callLog domain shifts reset t →
    Integrate.BatchSupply outer.protected c l v p a ys.toArray u t

theorem IntegratePlan.paired {other : Crypto.Baseline.BorrowScope}
    {g : Invocation c l v w p ys ps es t} {right : Delivery image g other}
    (d : IntegratePlan j rom a) (e : IntegratePlan right rom a)
    (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a) (same : stack u = stack w) :
    ∃ xs log powers front body zero totals setup callLog domain shifts reset rows m n,
      Nonempty (Integrated j rom a xs log powers front body zero totals setup callLog domain shifts reset rows m) ∧
      Nonempty (Integrated right rom a xs log powers front body zero totals setup callLog domain shifts reset rows n) ∧
      Accumulator.Stored l v a.sum m.mem ∧
      Accumulator.Stored l v a.sum n.mem := by
  obtain ⟨xs,log,powers,front,body,zero,totals,setup,callLog,domain,shifts,reset,b,z,
      ⟨left⟩,⟨otherRun⟩,first,second⟩ := d.start.paired e.start ok same
  obtain ⟨rows,m,n,run,r⟩ := (d.resources left).paired (e.resources otherRun) same
    (Integrate.start left.run.done first) (Integrate.start otherRun.run.done second)
  exact ⟨xs,log,powers,front,body,zero,totals,setup,callLog,domain,shifts,reset,rows,m,n,
    ⟨⟨b,left,run⟩⟩,⟨⟨z,otherRun,r⟩⟩,run.done.stored,r.done.stored⟩

#print axioms IntegratePlan.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge.Delivery
