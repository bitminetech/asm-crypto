import Proofs.KzgVerifyCellKzgProofBatch.RISCVScaledFlow
import Proofs.KzgVerifyCellKzgProofBatch.RISCVScaleTerms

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

theorem terms (rdy : Arithmetic ctx child img)
    (firstCPU : Rights ctx s) (secondCPU : Rights ctx t) (env other : Ambient ctx.parent) (tick : Nat)
    (lx : Live ctx.parent start s x) (ly : Live ctx.parent finish t y)
    (d : ScalePlan j rom a) (e : ScalePlan right rom a)
    (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a) (same : stack u = stack w) :
    ∃ xs log powers front body zero totals setup callLog domain shifts reset rows args resultLog weights layout final m n,
      Nonempty (Terms j rom a xs log powers front body zero totals setup callLog domain shifts reset rows args resultLog weights layout final m) ∧
      Nonempty (Terms right rom a xs log powers front body zero totals setup callLog domain shifts reset rows args resultLog weights layout final n) ∧
      Together ctx child env other tick start s x finish t y (nativeEvents (xs ++ log ++ powers ++ front ++ body ++ zero ++ totals ++ setup ++ callLog ++ domain ++ shifts ++ reset ++ rows ++ args ++ resultLog ++ weights ++ layout ++ final)) m n := by
  obtain ⟨xs,log,powers,front,body,zero,totals,setup,callLog,domain,shifts,reset,rows,args,resultLog,weights,b,z,
      ⟨left⟩,⟨otherRun⟩,both⟩ := scaled rdy firstCPU secondCPU env other tick lx ly d e ok same
  obtain ⟨one⟩ := d.combine left
  obtain ⟨two⟩ := e.combine otherRun
  obtain ⟨layout,final,m,n,⟨L⟩,⟨R⟩⟩ := one.pair two left.run.done otherRun.run.done ok same
    (left.inputs ok d.held) (otherRun.inputs ok e.held)
  exact ⟨xs,log,powers,front,body,zero,totals,setup,callLog,domain,shifts,reset,rows,args,resultLog,weights,layout,final,m,n,
    ⟨⟨b,left,L⟩⟩,⟨⟨z,otherRun,R⟩⟩,
    by simpa only [List.append_assoc] using (both.continueWith (ys := layout ++ final)
      (fun g => combination rdy.g1 g L.site L.path L.body) (fun g => combination rdy.g1 g R.site R.path R.body))⟩
#print axioms terms
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
