import Proofs.KzgVerifyCellKzgProofBatch.RISCVWeightedFlow
import Proofs.KzgVerifyCellKzgProofBatch.RISCVIntegrationFlow
import Proofs.KzgVerifyCellKzgProofBatch.RISCVExponentFlow
import Proofs.KzgVerifyCellKzgProofBatch.RISCVIntegratePair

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

structure Arithmetic (ctx : Context) (child : Extension ctx) (img : Image) : Prop where
  hash : Contains child (Hashing ctx img)
  mul : Contains child (Multiplying ctx)
  g1 : Contains child (Combining ctx)
  decode : Contains child (Decoder ctx)
  roots : Contains child (Generating ctx)
  win : RootWindows ctx
  rev : ReversalCode ctx
  interp : Contains child (Interpolating ctx)
  pow : Contains child (Exponentiating ctx)
  windows : PowerWindows ctx

theorem Together.continueWith {i k : CPU} {xs ys : Events}
    (prior : Together ctx child env other tick start s x finish t y (nativeEvents xs) u w)
    (left : Rights ctx u → Flow ctx child u (nativeEvents ys) i)
    (second : Rights ctx w → Flow ctx child w (nativeEvents ys) k) :
    Together ctx child env other tick start s x finish t y (nativeEvents (xs ++ ys)) i k := by
  obtain ⟨_,_,_,_,va,vb⟩ := prior
  obtain ⟨_,_,one⟩ := va.follow (left va.rights)
  obtain ⟨_,_,two⟩ := vb.follow (second vb.rights)
  rw [nativeEvents,List.map_append]
  exact ⟨_,_,_,_,one,two⟩

theorem integrated (rdy : Arithmetic ctx child img)
    (firstCPU : Rights ctx s) (secondCPU : Rights ctx t) (env other : Ambient ctx.parent) (tick : Nat)
    (lx : Live ctx.parent start s x) (ly : Live ctx.parent finish t y)
    (d : IntegratePlan j rom a) (e : IntegratePlan right rom a)
    (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a) (same : stack u = stack w) :
    ∃ xs log powers front body zero totals setup callLog domain shifts reset rows m n,
      Nonempty (Integrated j rom a xs log powers front body zero totals setup callLog domain shifts reset rows m) ∧
      Nonempty (Integrated right rom a xs log powers front body zero totals setup callLog domain shifts reset rows n) ∧
      Accumulator.Stored l v a.sum m.mem ∧
      Accumulator.Stored l v a.sum n.mem ∧
      Together ctx child env other tick start s x finish t y
        (nativeEvents (xs ++ log ++ powers ++ front ++ body ++ zero ++ totals ++ setup ++ callLog ++ domain ++ shifts ++ reset ++ rows)) m n := by
  obtain ⟨xs,log,powers,front,body,zero,totals,setup,callLog,domain,shifts,reset,b,z,
      ⟨left⟩,⟨otherRun⟩,first,second⟩ := d.start.paired e.start ok same
  obtain ⟨_,_,va⟩ := (cleared rdy.hash rdy.mul rdy.g1 rdy.decode rdy.roots rdy.win rdy.rev
    firstCPU d.start.start.start.start.init.drive.text left).visit env tick lx
  obtain ⟨_,_,vb⟩ := (cleared rdy.hash rdy.mul rdy.g1 rdy.decode rdy.roots rdy.win rdy.rev
    secondCPU e.start.start.start.start.init.drive.text otherRun).visit other tick ly
  obtain ⟨rows,m,n,run,r,both⟩ := integrate rdy.interp rdy.mul rdy.decode (d.resources left) (e.resources otherRun) same
    (Integrate.start left.run.done first) (Integrate.start otherRun.run.done second)
    va.rights vb.rights env other _ va.live vb.live
  exact ⟨xs,log,powers,front,body,zero,totals,setup,callLog,domain,shifts,reset,rows,m,n,
    ⟨⟨b,left,run⟩⟩,⟨⟨z,otherRun,r⟩⟩,run.done.stored,r.done.stored,
    by simpa only [nativeEvents,List.map_append] using Together.append va vb both⟩
#print axioms Together.continueWith
#print axioms integrated
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
