import Proofs.KzgRecoverCellsAndKzgProofs.RISCVCosetVisit

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 12000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Native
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
variable {ctx : Context} {s t u w : CPU} {e f d : Log} {ops body : Events}
    {child : Extension ctx} {v : Input} {l : Layout} {ys : List CosetEvals} {ps : List KZGProof}

open Crypto.BlsClearCofactor.RISCV64 (Included)
variable {env : Ambient ctx.parent} {tick : Nat} {m n q : Machine} {x y z : CPU}
    {other : Ambient ctx.parent} {a b first second : CPU}

open Entrance
open Crypto.BlsFp12Frobenius.RISCV64 (nativeRights)
open Crypto.Kzg.CosetFft.RISCV64 (Call scope Environment Verified)
open Crypto.Kzg.Interpolate.RISCV64 (narrow)
variable {base : Addr} {c : Call base} {schedule : Environment base c.cpu}

open Spectral (Twisted Turn Data target)
open Crypto.Kzg.CosetFft.RISCV64 (paired_scheduled)
variable {stage : Transforms.Step}

def Includes {ctx : Context} {s : CPU} (j : Twisted stage ctx.place s) :=
  Included (scope (target ctx.place stage) j.callee.cpu) ctx.parent

theorem turnPair (accept : Contains child (Twisting ctx)) (text : ProtectedText ctx)
    (j : Twisted stage ctx.place s) (k : Twisted stage ctx.place t)
    (ij : Includes (ctx := ctx) j) (ik : Includes (ctx := ctx) k)
    (d : Data stage l v u ys s) (h : Data stage l v w ys t)
    (top : s.reg 2 = t.reg 2) (g : Rights ctx s) (r : Rights ctx t)
    (env other : Ambient ctx.parent) (tick : Nat)
    (lx : Live ctx.parent m s x) (ly : Live ctx.parent n t y) :
    ∃ xs log left right, Turn j xs log left ∧ Turn k xs log right ∧
      Together ctx child env other tick m s x n t y (nativeEvents (xs ++ log)) left right := by
  obtain ⟨xs,p,q,len⟩ := j.ready.paired k.ready
  have first := Flow.wrapper (child := child) g p
  have next := Flow.wrapper (child := child) r q
  rw [← j.machine] at first
  rw [← k.machine] at next
  obtain ⟨_,_,va⟩ := first.visit env tick lx
  obtain ⟨_,_,vb⟩ := next.visit other tick ly
  let index := tick + (nativeEvents xs).length
  obtain ⟨log,out,last,one,two⟩ := paired_scheduled (a := j.callee) (b := k.callee)
    (adapted (c := j.callee) j.ambient ij env index va.live)
    (adapted (c := k.callee) k.ambient ik other index vb.live)
    (j.same k d h top)
  have size : (Crypto.Kzg.CosetFft.RISCV64.args j.callee.cpu).n = 8192 := by rw [j.request_eq d];rfl
  have cost := Cosets.limit (Cosets.collect one) size j.degreeEq
  obtain ⟨_,west⟩ := cosetVisit (schedule := j.ambient) accept text va.rights va.live ij one
  obtain ⟨_,east⟩ := cosetVisit (schedule := k.ambient) accept text vb.rights vb.live ik two
  refine ⟨xs,log,_,_,⟨p,len,Cosets.collect one,cost⟩,⟨q,len,Cosets.collect two,cost⟩,?_⟩
  simp only [nativeEvents,List.map_append]
  exact ⟨_,_,_,_,va.append west,vb.append east⟩

#print axioms turnPair
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Native
