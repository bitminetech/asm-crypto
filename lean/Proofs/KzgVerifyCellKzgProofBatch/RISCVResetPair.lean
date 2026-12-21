import Proofs.KzgVerifyCellKzgProofBatch.RISCVResetJourney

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


structure ResetPlan (j : Delivery image h outer) (rom : Rom) (a : Values) : Prop where
  start : ShiftPlan j rom a
  held : j.Held (Columns.area l v 4)
  resources : ∀ {xs log powers front body zero totals setup callLog domain shifts t},
    Shifted j rom a xs log powers front body zero totals setup callLog domain shifts t →
    Reset.Plan c l v p a u t

theorem ResetPlan.paired {other : Crypto.Baseline.BorrowScope}
    {g : Invocation c l v w p ys ps es t} {right : Delivery image g other}
    (d : ResetPlan j rom a) (e : ResetPlan right rom a)
    (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a) (same : stack u = stack w) :
    ∃ xs log powers front body zero totals setup callLog domain shifts reset m n,
      Nonempty (Cleared j rom a xs log powers front body zero totals setup callLog domain shifts reset m) ∧
      Nonempty (Cleared right rom a xs log powers front body zero totals setup callLog domain shifts reset n) ∧
      Accumulator.Progress l v a ys.toArray 0 m.mem ∧
      Accumulator.Progress l v a ys.toArray 0 n.mem := by
  obtain ⟨xs,log,powers,front,body,zero,totals,setup,callLog,domain,shifts,b,z,⟨left⟩,⟨otherRun⟩⟩ :=
    d.start.paired e.start ok same
  obtain ⟨reset,m,n,run,r⟩ := (d.resources left).paired (e.resources otherRun)
  let lft : Cleared j rom a xs log powers front body zero totals setup callLog domain shifts reset m :=
    ⟨b,left,run⟩
  let rgt : Cleared right rom a xs log powers front body zero totals setup callLog domain shifts reset n :=
    ⟨z,otherRun,r⟩
  exact ⟨xs,log,powers,front,body,zero,totals,setup,callLog,domain,shifts,reset,m,n,
    ⟨lft⟩,⟨rgt⟩,lft.progress ok d.held,rgt.progress ok e.held⟩

#print axioms ResetPlan.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge.Delivery
