import Proofs.KzgVerifyCellKzgProofBatch.RISCVInnerFlow
import Proofs.KzgVerifyCellKzgProofBatch.RISCVInterpolationPair
import Proofs.KzgVerifyCellKzgProofBatch.RISCVIntegrateLoop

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

open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restrictPerm)
open Crypto.BlsHashToG2Point.RISCV64.Stages (exclusive_cell)
open Crypto.Kzg.Interpolate.RISCV64 (FullCall FullEnvironment fullScope scope full_held narrow)
open Crypto.Kzg.ComputeCells.RISCV64 (Holds)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeRights)
open Crypto.BlsClearCofactor.RISCV64 (Included)
open Entrance.Integrate (target Request entered)
local notation "Interp" => Crypto.Kzg.Interpolate.RISCV64.Native
local notation "mask" => Crypto.Kzg.Interpolate.RISCV64.retained
variable {base : Addr} {c : FullCall base} {schedule : FullEnvironment base c.cpu}
  {env : Ambient ctx.parent} {m n : Machine} {x z : CPU} {tick : Nat}
open Entrance (stack)
variable {a : Values} {poly : Array CosetEvals} {i : Nat}
  {h : Entrance.Integrate.Visit ctx.place l v p a poly u i s}
  {r : Request ctx.place s} {other : Ambient ctx.parent} {y : CPU}
  {second : Entrance.Integrate.Visit ctx.place l v p a poly w i t}
  {q : Request ctx.place t} {xs : Events}


theorem coefficients (mul : Contains child (Multiplying ctx)) (add : Contains child (Decoder ctx))
    (g : Rights ctx s) (r : Entrance.Integrate.InnerRun ctx.place l v p a poly u i s ops t) :
    Flow ctx child s (nativeEvents ops) t := by
  obtain ⟨_,_,_,_,_,_,rfl,head,_,turns,_,tail,_,rfl⟩ := r.ran
  have start := Flow.wrapper (child := child) g head
  have mid := start.append (updates mul add start.next turns)
  simpa only [nativeEvents,List.map_append] using mid.append (.wrapper mid.next tail)

theorem rowPair (accept : Contains child (Interpolating ctx))
    (mul : Contains child (Multiplying ctx)) (add : Contains child (Decoder ctx))
    (d : Entrance.Integrate.Access ctx.parent.protected h r)
    (b : Entrance.Integrate.Access ctx.parent.protected second q)
    (same : stack u = stack w)
    (g : Rights ctx s) (k : Rights ctx t) (env other : Ambient ctx.parent) (tick : Nat)
    (lx : Live ctx.parent m s x) (ly : Live ctx.parent n t y) :
    ∃ log left right, Entrance.Integrate.RowRun ctx.parent.protected ctx.place l v p a poly u i s log left ∧
      Entrance.Integrate.RowRun ctx.parent.protected ctx.place l v p a poly w i t log right ∧
      Together ctx child env other tick m s x n t y (nativeEvents log) left right := by
  obtain ⟨xs,body,out,last,L,R,_,_,_,_,va,vb⟩ := rowCalls accept d b same g k env other tick lx ly
  obtain ⟨turns,left,right,lh,rh⟩ := (d.after L).paired (b.after R) L.result R.result same
  obtain ⟨_,_,one⟩ := va.follow (coefficients mul add va.rights lh)
  obtain ⟨_,_,two⟩ := vb.follow (coefficients mul add vb.rights rh)
  refine ⟨xs ++ body ++ turns,left,right,⟨h,r,xs,body,turns,out,rfl,d.extra,L,lh⟩,
    ⟨second,q,xs,body,turns,last,rfl,b.extra,R,rh⟩,?_⟩
  rw [nativeEvents,List.map_append]
  exact ⟨_,_,_,_,one,two⟩

#print axioms coefficients
#print axioms rowPair
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
