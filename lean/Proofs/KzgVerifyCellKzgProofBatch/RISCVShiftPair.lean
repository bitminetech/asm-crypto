import Proofs.KzgVerifyCellKzgProofBatch.RISCVShifted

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


structure ShiftPlan (j : Delivery image h outer) (rom : Rom) (a : Values) : Prop where
  start : Expand j rom a
  held : j.Held l.indices.area
  stored : BatchImages.IndexCheck.Stored l.indices (.cell v) s.mem
  pointer : s.reg 19 = Shifts.indices l v
  resources : ∀ {xs log powers front body zero totals setup callLog domain t},
    Expanded j rom a xs log powers front body zero totals setup callLog domain t →
    Blocks.Installed c t ∧ Shift.Supply c l v p a u (Shift.init t)

theorem ShiftPlan.paired {other : Crypto.Baseline.BorrowScope}
    {g : Invocation c l v w p ys ps es t} {right : Delivery image g other}
    (d : ShiftPlan j rom a) (e : ShiftPlan right rom a)
    (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a) (same : stack u = stack w) :
    ∃ xs log powers front body zero totals setup callLog domain shifts m n,
      Nonempty (Shifted j rom a xs log powers front body zero totals setup callLog domain shifts m) ∧
      Nonempty (Shifted right rom a xs log powers front body zero totals setup callLog domain shifts n) := by
  obtain ⟨xs,log,powers,front,body,zero,totals,setup,callLog,domain,b,z,⟨left⟩,⟨otherRun⟩⟩ :=
    d.start.paired e.start ok same
  obtain ⟨i,one⟩ := d.resources left
  obtain ⟨k,two⟩ := e.resources otherRun
  have first := left.entry ok i d.held d.stored d.pointer
  have second := otherRun.entry ok k e.held e.stored e.pointer
  obtain ⟨shifts,m,n,run,r⟩ := first.paired second ok same one two
  exact ⟨xs,log,powers,front,body,zero,totals,setup,callLog,domain,shifts,m,n,
    ⟨⟨b,left,run⟩⟩,⟨⟨z,otherRun,r⟩⟩⟩

#print axioms ShiftPlan.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge.Delivery
