import Proofs.KzgVerifyCellKzgProofBatch.RISCVDecisionFlow
import Proofs.KzgVerifyCellKzgProofBatch.RISCVCalculatedFlow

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

theorem succeeded (point : Contains child (PointWork ctx)) (check : Contains child (Checking ctx))
    (rdy : Arithmetic ctx child img)
    (firstCPU : Rights ctx s) (secondCPU : Rights ctx t) (env other : Ambient ctx.parent) (tick : Nat)
    (lx : Live ctx.parent start s x) (ly : Live ctx.parent finish t y)
    (d : SuccessPlan j rom a) (e : SuccessPlan right rom a)
    (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a) (same : stack u = stack w) :
    ∃ xs m n, Success j rom a xs m ∧ Success right rom a xs n ∧
      Together ctx child env other tick start s x finish t y xs m n := by
  obtain ⟨_,_,_,b,f,_,_,_,_,va,vb⟩ :=
    calculated rdy firstCPU secondCPU env other tick lx ly d.packet.start e.packet.start ok same
  obtain ⟨_,m,n,r,q⟩ := (d.packet.resources b).paired (e.packet.resources f) same ok
    (b.inputs d.packet.start) (f.inputs e.packet.start)
  have first := d.ready ok (.mk b r)
  have second := e.ready ok (.mk f q)
  have eq : m.reg 2 = n.reg 2 := by
    rw [(Verdict.mk b r).stackPost,(Verdict.mk f q).stackPost,same]
  obtain ⟨_,_,one⟩ := va.follow (pairing point check va.rights first r)
  obtain ⟨_,_,two⟩ := vb.follow (pairing point check vb.rights second q)
  obtain ⟨_,_,left⟩ := one.follow (.wrapper one.rights first.path)
  obtain ⟨fend,yend,right⟩ := two.follow (.wrapper two.rights second.path)
  refine ⟨_,_,Epilogue.finish n,.mk (.mk b r) first.path,?_,_,_,fend,yend,left,?_⟩
  · rw [first.trace second eq]
    exact .mk (.mk f q) second.path
  · rw [first.trace second eq]
    exact right

#print axioms succeeded
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
