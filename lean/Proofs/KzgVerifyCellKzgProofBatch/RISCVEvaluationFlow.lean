import Proofs.KzgVerifyCellKzgProofBatch.RISCVIntegratedFlow
import Proofs.KzgVerifyCellKzgProofBatch.RISCVCombinationEvaluatePair

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 12000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Crypto.Baseline (BorrowScope Address Authority)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (decodeChunk)
open Crypto.BlsG2Uncompress.RISCV64 (Walk TextImage)
open Crypto.BlsClearCofactor.RISCV64 (Ambient Live)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Log Allowed Grants)
open Crypto.Kzg.G1Lincomb.RISCV64 (Events)
open Crypto.BlsXmd.RISCV64 (Plain)
local notation "StagesRun" => Crypto.Kzg.VerifyImpl.RISCV64.Stages.Scheduled
open EthLib.Cryptography.Kzg (KZGProof CosetEvals)
open Table (Prefix)
open Validation (rows journal)
variable {ctx : Context} {s t u w : CPU} {e f d : Log} {ops body : Events}
    {child : Extension ctx} {v : Input} {l : Layout} {p : Prefix} {ys : List CosetEvals} {ps : List KZGProof}

open Entrance
open Crypto.Kzg.G1Lincomb.RISCV64 (Rom)
open Crypto.Kzg.CellChallenge.RISCV64 (Image)
open Entrance.Challenge (Invocation Delivery)
variable {img : Image} {rom : Rom} {a : Values}
  {es : Array CellChallenge.Entry} {h : Invocation ctx.place l v u p ys ps es s}
  {j : Delivery img h ctx.parent}
  {g : Invocation ctx.place l v w p ys ps es t} {right : Delivery img g ctx.parent}
  {env other : Ambient ctx.parent} {tick : Nat} {start finish : Machine} {x y : CPU}
open Entrance.Challenge.Delivery

theorem evaluated (rdy : Arithmetic ctx child img)
    (firstCPU : Rights ctx s) (secondCPU : Rights ctx t) (env other : Ambient ctx.parent) (tick : Nat)
    (lx : Live ctx.parent start s x) (ly : Live ctx.parent finish t y)
    (d : EvaluatePlan j rom a) (e : EvaluatePlan right rom a)
    (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a) (same : stack u = stack w) :
    ∃ xs log powers front body zero totals setup callLog domain shifts reset rows args resultLog m n,
      Nonempty (Evaluated j rom a xs log powers front body zero totals setup callLog domain shifts reset rows args resultLog m) ∧
      Nonempty (Evaluated right rom a xs log powers front body zero totals setup callLog domain shifts reset rows args resultLog n) ∧
      Together ctx child env other tick start s x finish t y (nativeEvents (xs ++ log ++ powers ++ front ++ body ++ zero ++ totals ++ setup ++ callLog ++ domain ++ shifts ++ reset ++ rows ++ args ++ resultLog)) m n := by
  obtain ⟨xs,log,powers,front,body,zero,totals,setup,callLog,domain,shifts,reset,rows,b,z,
      ⟨left⟩,⟨otherRun⟩,first,second,both⟩ := integrated rdy firstCPU secondCPU env other tick lx ly d.start e.start ok same
  obtain ⟨permit⟩ := d.resources left
  obtain ⟨permit'⟩ := e.resources otherRun
  have one := Linear.interpolantInputs d.origin (left.settings d.held d.stored) first
  have two := Linear.interpolantInputs e.origin (otherRun.settings e.held e.stored) second
  obtain ⟨args,resultLog,m,n,⟨run⟩,⟨r⟩⟩ := permit.pair permit' left.run.done otherRun.run.done
    (left.key d.pointer) left.pointer (otherRun.key e.pointer) otherRun.pointer ok same one two
  exact ⟨xs,log,powers,front,body,zero,totals,setup,callLog,domain,shifts,reset,rows,args,resultLog,m,n,
    ⟨⟨b,left,run⟩⟩,⟨⟨z,otherRun,r⟩⟩,
    by simpa only [List.append_assoc] using (both.continueWith (ys := args ++ resultLog)
      (fun g => combination rdy.g1 g run.site run.path run.body) (fun g => combination rdy.g1 g r.site r.path r.body))⟩
#print axioms evaluated
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
