import Proofs.KzgVerifyCellKzgProofBatch.RISCVExpansionWeighted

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


structure Expand (j : Delivery image h outer) (rom : Rom) (a : Values) : Prop where
  start : Continue j rom a
  resources : ∀ {xs log powers front body zero totals setup callLog t},
    Weighted j rom a xs log powers front body zero totals setup callLog t →
    Nonempty (Expansion.Supply c t)

theorem Expand.paired {other : Crypto.Baseline.BorrowScope}
    {g : Invocation c l v w p ys ps es t} {right : Delivery image g other}
    (d : Expand j rom a) (e : Expand right rom a)
    (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a) (same : stack u = stack w) :
    ∃ xs log powers front body zero totals setup callLog domain m n,
      Nonempty (Expanded j rom a xs log powers front body zero totals setup callLog domain m) ∧
      Nonempty (Expanded right rom a xs log powers front body zero totals setup callLog domain n) := by
  obtain ⟨xs,log,powers,front,body,zero,totals,setup,callLog,b,z,⟨left⟩,⟨otherRun⟩⟩ :=
    d.start.paired e.start ok same
  obtain ⟨one⟩ := d.resources left
  obtain ⟨two⟩ := e.resources otherRun
  obtain ⟨domain,m,n,run,r⟩ := one.paired two left.bank otherRun.bank same
  exact ⟨xs,log,powers,front,body,zero,totals,setup,callLog,domain,m,n,
    ⟨⟨b,left,run⟩⟩,⟨⟨z,otherRun,r⟩⟩⟩

#print axioms Expand.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge.Delivery
