import Proofs.KzgVerifyCellKzgProofBatch.X86Shifted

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


structure ShiftPlan (j : Delivery image h outer) (rom : Rom) (a : Values) : Prop where
  start : Expand j rom a
  held : j.Held l.indices.area
  stored : BatchImages.IndexCheck.Stored l.indices (.cell v) (byteView s.mem)
  pointer : s.regs.get .r12 = Shifts.indices l v
  live : s.ms = none
  resources : ∀ {xs log powers front body zero totals setup callLog domain t},
    Expanded j rom a xs log powers front body zero totals setup callLog domain t →
    Blocks.Installed c t ∧ Shift.Grants c .init t ∧ Shift.Supply c l v p a u (Shift.init t)

theorem ShiftPlan.paired {other : Crypto.Baseline.BorrowScope}
    {g : Invocation c l v w p ys ps es t} {right : Delivery image g other}
    (d : ShiftPlan j rom a) (e : ShiftPlan right rom a)
    (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a) (same : stack u = stack w) :
    ∃ xs log powers front body zero totals setup callLog domain shifts m n,
      Nonempty (Shifted j rom a xs log powers front body zero totals setup callLog domain shifts m) ∧
      Nonempty (Shifted right rom a xs log powers front body zero totals setup callLog domain shifts n) := by
  obtain ⟨xs,log,powers,front,body,zero,totals,setup,callLog,domain,b,z,⟨left⟩,⟨otherRun⟩⟩ :=
    d.start.paired e.start ok same
  obtain ⟨i,ri,one⟩ := d.resources left
  obtain ⟨k,rk,two⟩ := e.resources otherRun
  have first := left.entry ok i d.held d.stored d.pointer d.live ri
  have second := otherRun.entry ok k e.held e.stored e.pointer e.live rk
  obtain ⟨shifts,m,n,run,r⟩ := first.paired second ok same one two
  exact ⟨xs,log,powers,front,body,zero,totals,setup,callLog,domain,shifts,m,n,
    ⟨⟨b,left,run⟩⟩,⟨⟨z,otherRun,r⟩⟩⟩

#print axioms ShiftPlan.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge.Delivery
