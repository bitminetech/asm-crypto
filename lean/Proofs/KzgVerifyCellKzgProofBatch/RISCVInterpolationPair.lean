import Proofs.KzgVerifyCellKzgProofBatch.RISCVInterpolationVisit
import Proofs.KzgVerifyCellKzgProofBatch.RISCVTogether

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

def within (d : Entrance.Integrate.Access ctx.parent.protected h r) :
    ∀ q, (scope (target ctx.place) r.child.cpu).protected q → ctx.parent.protected q :=
  fun q hit => d.covers q (r.cover q hit)

theorem interpolateAt (accept : Contains child (Interpolating ctx))
    (d : Entrance.Integrate.Access ctx.parent.protected h r)
    (path : Entrance.Blocks.Path ctx.place s xs (entered ctx.place s)) (count : xs.length = 11)
    (g : Rights ctx r.child.cpu) (live : Live ctx.parent m r.child.cpu x)
    (run : Interp r.child (adapted r.env (within d) env tick live) body z)
    (cost : body.length ≤ Entrance.Integrate.budget) :
    ∃ after last, Entrance.Integrate.Interpolation h r xs body after ∧
      Visit ctx child env tick m r.child.cpu x (nativeEvents body) last after z := by
  let e := adapted r.env (within d) env tick live
  have held : ∀ q, r.holds q → Holds e.schedule q :=
    fun q hit i s => ((Rebase.enter env.schedule tick live.agree).preserves i s q (d.covers q hit)).symm
  have result : Entrance.Integrate.Interpolation h r xs body (view (mask r.holds) z) :=
    ⟨path,count,⟨⟨e,z,run,held,rfl⟩,cost⟩,d.held⟩
  obtain ⟨n,walk⟩ := interpolation accept g live (within d) d.extra d.covers run (d.after result).image
  exact ⟨_,n,result,walk⟩

theorem rowCalls (accept : Contains child (Interpolating ctx))
    (d : Entrance.Integrate.Access ctx.parent.protected h r)
    (b : Entrance.Integrate.Access ctx.parent.protected second q)
    (same : stack u = stack w)
    (g : Rights ctx s) (k : Rights ctx t) (env other : Ambient ctx.parent) (tick : Nat)
    (lx : Live ctx.parent m s x) (ly : Live ctx.parent n t y) :
    ∃ xs body left right, Entrance.Integrate.Interpolation h r xs body left ∧
      Entrance.Integrate.Interpolation second q xs body right ∧
      Together ctx child env other tick m s x n t y (nativeEvents (xs ++ body)) left right := by
  obtain ⟨xs,L,R,count⟩ := h.paired second same
  have first := Flow.wrapper (child := child) g L
  have next := Flow.wrapper (child := child) k R
  rw [← r.cpu] at first
  rw [← q.cpu] at next
  obtain ⟨_,_,va⟩ := first.visit env tick lx
  obtain ⟨_,_,vb⟩ := next.visit other tick ly
  let index := tick + (nativeEvents xs).length
  obtain ⟨log,out,last,one,two,bound⟩ := Crypto.Kzg.Interpolate.RISCV64.bounded_pair
    (a := r.child) (b := q.child)
    (adapted r.env (within d) env index va.live) (adapted q.env (within b) other index vb.live)
    (h.shared second same r q)
  obtain ⟨left,_,j,l0⟩ := interpolateAt accept d L count va.rights va.live one bound
  obtain ⟨right,_,f,r0⟩ := interpolateAt accept b R count vb.rights vb.live two bound
  refine ⟨xs,log,left,right,j,f,?_⟩
  have done := Together.append va vb (f := nativeEvents log) (first := left) (second := right)
    ⟨_,_,_,_,l0,r0⟩
  simpa only [nativeEvents,List.map_append] using done

#print axioms interpolateAt
#print axioms rowCalls
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
