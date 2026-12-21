import Proofs.KzgVerifyCellKzgProofBatch.RISCVCombinationScaled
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


structure ScalePlan (j : Delivery image h outer) (rom : Rom) (a : Values) : Prop where
  start : EvaluatePlan j rom a
  held : j.Held (Columns.area l v 3)
  resources : ∀ {xs log powers front body zero totals setup callLog domain shifts reset rows args resultLog t},
    Evaluated j rom a xs log powers front body zero totals setup callLog domain shifts reset rows args resultLog t →
    Blocks.Installed c t ∧ Scale.Grants c .init t ∧
      Scale.BatchSupply c l v p a ys.toArray u (Scale.init t)
  combine : ∀ {xs log powers front body zero totals setup callLog domain shifts reset rows args resultLog weights t},
    Scaled j rom a xs log powers front body zero totals setup callLog domain shifts reset rows args resultLog weights t → Nonempty (Combination.ScaledPermit c rom l v a u t)

theorem ScalePlan.paired {other : Crypto.Baseline.BorrowScope}
    {g : Invocation c l v w p ys ps es t} {right : Delivery image g other}
    (d : ScalePlan j rom a) (e : ScalePlan right rom a)
    (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a) (same : stack u = stack w) :
    ∃ xs log powers front body zero totals setup callLog domain shifts reset rows args resultLog weights m n,
      Nonempty (Scaled j rom a xs log powers front body zero totals setup callLog domain shifts reset rows args resultLog weights m) ∧
      Nonempty (Scaled right rom a xs log powers front body zero totals setup callLog domain shifts reset rows args resultLog weights n) := by
  obtain ⟨xs,log,powers,front,body,zero,totals,setup,callLog,domain,shifts,reset,rows,args,resultLog,b,z,
      ⟨left⟩,⟨otherRun⟩⟩ := d.start.paired e.start ok same
  obtain ⟨img,access,supply⟩ := d.resources left
  obtain ⟨img',access',supply'⟩ := e.resources otherRun
  have first : Scale.Plan c l v p a ys.toArray u b := ⟨left.start img access,supply⟩
  have second : Scale.Plan c l v p a ys.toArray w z := ⟨otherRun.start img' access',supply'⟩
  obtain ⟨weights,m,n,run,r⟩ := first.paired second same
  exact ⟨xs,log,powers,front,body,zero,totals,setup,callLog,domain,shifts,reset,rows,args,resultLog,weights,m,n,
    ⟨⟨b,left,run⟩⟩,⟨⟨z,otherRun,r⟩⟩⟩

#print axioms ScalePlan.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge.Delivery
