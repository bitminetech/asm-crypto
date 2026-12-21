import Proofs.KzgVerifyCellKzgProofBatch.RISCVEvaluationFlow
import Proofs.KzgVerifyCellKzgProofBatch.RISCVScaleFlow
import Proofs.KzgVerifyCellKzgProofBatch.RISCVScalePlan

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

theorem scaled (rdy : Arithmetic ctx child img)
    (firstCPU : Rights ctx s) (secondCPU : Rights ctx t) (env other : Ambient ctx.parent) (tick : Nat)
    (lx : Live ctx.parent start s x) (ly : Live ctx.parent finish t y)
    (d : ScalePlan j rom a) (e : ScalePlan right rom a)
    (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a) (same : stack u = stack w) :
    ∃ xs log powers front body zero totals setup callLog domain shifts reset rows args resultLog weights m n,
      Nonempty (Scaled j rom a xs log powers front body zero totals setup callLog domain shifts reset rows args resultLog weights m) ∧
      Nonempty (Scaled right rom a xs log powers front body zero totals setup callLog domain shifts reset rows args resultLog weights n) ∧
      Together ctx child env other tick start s x finish t y (nativeEvents (xs ++ log ++ powers ++ front ++ body ++ zero ++ totals ++ setup ++ callLog ++ domain ++ shifts ++ reset ++ rows ++ args ++ resultLog ++ weights)) m n := by
  obtain ⟨xs,log,powers,front,body,zero,totals,setup,callLog,domain,shifts,reset,rows,args,resultLog,b,z,
      ⟨left⟩,⟨otherRun⟩,both⟩ := evaluated rdy firstCPU secondCPU env other tick lx ly d.start e.start ok same
  obtain ⟨img,access,supply⟩ := d.resources left
  obtain ⟨img',access',supply'⟩ := e.resources otherRun
  have first : Scale.Plan ctx.place l v p a ys.toArray u b := ⟨left.start img access,supply⟩
  have second : Scale.Plan ctx.place l v p a ys.toArray w z := ⟨otherRun.start img' access',supply'⟩
  obtain ⟨weights,m,n,run,r⟩ := first.paired second same
  exact ⟨xs,log,powers,front,body,zero,totals,setup,callLog,domain,shifts,reset,rows,args,resultLog,weights,m,n,
    ⟨⟨b,left,run⟩⟩,⟨⟨z,otherRun,r⟩⟩,
    by simpa only [List.append_assoc] using (both.continueWith (ys := weights)
      (fun g => scale rdy.pow rdy.windows rdy.mul g run) (fun g => scale rdy.pow rdy.windows rdy.mul g r))⟩
#print axioms scaled
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
