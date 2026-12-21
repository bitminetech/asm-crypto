import Proofs.KzgRecoverCellsAndKzgProofs.RISCVFirstCosetFlow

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

open Crypto.BlsMillerLoop (Stack)

attribute [local irreducible] FirstCoset.total Duplicate.cost

theorem secondCopy (p : SecondCopy.Plan ctx.place l v u) (q : SecondCopy.Plan ctx.place l v w)
    (aa : PipelineAccess ctx child l v u) (bb : PipelineAccess ctx child l v w)
    (sp : u.reg 2 = w.reg 2) (env other : Ambient ctx.parent) (tick : Nat)
    (lx : Live ctx.parent m u x) (ly : Live ctx.parent n w y) :
    ∃ history : SecondCopy.History, ∃ res s t, history.length ≤ SecondCopy.total v ∧
      SecondCopy.Reach ctx.place l v u history res s ∧ SecondCopy.Reach ctx.place l v w history res t ∧
      Together ctx child env other tick m u x n w y (nativeEvents history.events) s t := by
  obtain ⟨history,res,s,t,n,a,b,together⟩ := shift p.prior q.prior aa bb sp env other tick lx ly
  cases res with
  | none =>
    refine ⟨_,none,s,t,?_,.exit a,.exit b,?_⟩
    · simp only [SecondCopy.History.length,List.length_nil,SecondCopy.total]
      exact Nat.add_le_add n (Nat.zero_le _)
    · simpa only [SecondCopy.History.events,List.append_nil] using together
  | some ys =>
    obtain ⟨_,_,_,_,va,vb⟩ := together
    have st : (stack u).body = (stack w).body := by simp only [stack,Stack.body,sp]
    obtain ⟨xs,log,j,f,one,two,g,h⟩ :=
      a.complete.toBefore.run b.complete.toBefore (p.access a) (q.access b) st
    obtain ⟨ml,xl,west⟩ := va.follow (duplicate va.rights one)
    obtain ⟨mr,xr,east⟩ := vb.follow (duplicate vb.rights two)
    refine ⟨_,some ys,j,f,?_,.step a one (CosetPhase.afterCopy a.complete one g),
      .step b two (CosetPhase.afterCopy b.complete two h),?_⟩
    · simp only [SecondCopy.History.length,SecondCopy.total]
      exact Nat.add_le_add n (one.bound)
    · simp only [SecondCopy.History.events,nativeEvents,List.map_append]
      refine ⟨ml,xl,mr,xr,?_,?_⟩
      · simpa only [nativeEvents,List.map_append] using west
      · simpa only [nativeEvents,List.map_append] using east

#print axioms secondCopy
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Native
