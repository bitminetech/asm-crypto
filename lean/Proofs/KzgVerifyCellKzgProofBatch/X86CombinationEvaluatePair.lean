import Proofs.KzgVerifyCellKzgProofBatch.X86CombinationEvaluated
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


structure EvaluatePlan (j : Delivery image h outer) (rom : Rom) (a : Values) : Prop where
  start : IntegratePlan j rom a
  origin : ∃ raw, TrustedSetupOfBytes.reference raw = .ok v.setup
  held : j.Held l.setup
  stored : TrustedSetupOfBytes.Settings l.settings (byteView s.mem) v.setup
  pointer : s.regs.get .rbx = l.settings
  resources : ∀ {xs log powers front body zero totals setup callLog domain shifts reset rows t},
    Integrated j rom a xs log powers front body zero totals setup callLog domain shifts reset rows t →
    Nonempty (Combination.InterpolantPermit c rom l v a u t)

theorem EvaluatePlan.paired {other : Crypto.Baseline.BorrowScope}
    {g : Invocation c l v w p ys ps es t} {right : Delivery image g other}
    (d : EvaluatePlan j rom a) (e : EvaluatePlan right rom a)
    (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a) (same : stack u = stack w) :
    ∃ xs log powers front body zero totals setup callLog domain shifts reset rows args resultLog m n,
      Nonempty (Evaluated j rom a xs log powers front body zero totals setup callLog domain shifts reset rows args resultLog m) ∧
      Nonempty (Evaluated right rom a xs log powers front body zero totals setup callLog domain shifts reset rows args resultLog n) := by
  obtain ⟨xs,log,powers,front,body,zero,totals,setup,callLog,domain,shifts,reset,rows,b,z,
      ⟨left⟩,⟨otherRun⟩,first,second⟩ := d.start.paired e.start ok same
  obtain ⟨permit⟩ := d.resources left
  obtain ⟨permit'⟩ := e.resources otherRun
  have one := Linear.interpolantInputs d.origin (left.settings d.held d.stored) first
  have two := Linear.interpolantInputs e.origin (otherRun.settings e.held e.stored) second
  obtain ⟨args,resultLog,m,n,⟨run⟩,⟨r⟩⟩ := permit.pair permit' left.run.done otherRun.run.done
    (left.key d.pointer) (otherRun.key e.pointer) ok same one two
  exact ⟨xs,log,powers,front,body,zero,totals,setup,callLog,domain,shifts,reset,rows,args,resultLog,m,n,
    ⟨⟨b,left,run⟩⟩,⟨⟨z,otherRun,r⟩⟩⟩

#print axioms EvaluatePlan.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge.Delivery
