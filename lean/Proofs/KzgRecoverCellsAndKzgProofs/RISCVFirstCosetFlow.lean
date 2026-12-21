import Proofs.KzgRecoverCellsAndKzgProofs.RISCVNumeratorFlow
import Proofs.KzgRecoverCellsAndKzgProofs.RISCVCosetCouple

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

structure PipelineAccess (ctx : Context) (child : Extension ctx) (l : Layout) (v : Input) (u : CPU) : Prop
    extends Arithmetic ctx child l v u where
  turns : Contains child (Twisting ctx)
  text : ProtectedText ctx
  shift : ∀ {s hist ys}, Numerator.Reach ctx.place l v u hist (some ys) s →
    ∀ j : Spectral.Twisted .shift ctx.place s, Includes (ctx := ctx) j
  denominator : ∀ {s hist ys}, SecondCopy.Reach ctx.place l v u hist (some ys) s →
    ∀ j : Spectral.Twisted .denominator ctx.place s, Includes (ctx := ctx) j
  restore : ∀ {s hist ys}, Division.Reach ctx.place l v u hist (some ys) s →
    ∀ j : Spectral.Twisted .restore ctx.place s, Includes (ctx := ctx) j

theorem initial (p : Numerator.Plan ctx.place l v u) (q : Numerator.Plan ctx.place l v w)
    (aa : PipelineAccess ctx child l v u) (bb : PipelineAccess ctx child l v w)
    (sp : u.reg 2 = w.reg 2) (env other : Ambient ctx.parent) (tick : Nat)
    (lx : Live ctx.parent m u x) (ly : Live ctx.parent n w y) :
    ∃ history : Numerator.History, ∃ res s t, history.length ≤ Numerator.total v ∧
      Numerator.Reach ctx.place l v u history res s ∧ Numerator.Reach ctx.place l v w history res t ∧
      Together ctx child env other tick m u x n w y (nativeEvents history.events) s t := by
  obtain ⟨history,res,s,t,len,a,b⟩ := p.paired q sp
  obtain ⟨_,_,one⟩ := (numerator aa.toArithmetic a).visit env tick lx
  obtain ⟨_,_,two⟩ := (numerator bb.toArithmetic b).visit other tick ly
  exact ⟨_,_,_,_,len,a,b,_,_,_,_,one,two⟩

#print axioms initial

attribute [local irreducible] Numerator.total Cosets.cost

theorem shift (p : FirstCoset.Plan ctx.place l v u) (q : FirstCoset.Plan ctx.place l v w)
    (aa : PipelineAccess ctx child l v u) (bb : PipelineAccess ctx child l v w)
    (sp : u.reg 2 = w.reg 2) (env other : Ambient ctx.parent) (tick : Nat)
    (lx : Live ctx.parent m u x) (ly : Live ctx.parent n w y) :
    ∃ history : FirstCoset.History, ∃ res s t, history.length ≤ FirstCoset.total v ∧
      FirstCoset.Reach ctx.place l v u history res s ∧ FirstCoset.Reach ctx.place l v w history res t ∧
      Together ctx child env other tick m u x n w y (nativeEvents history.events) s t := by
  obtain ⟨history,res,s,t,n,a,b,together⟩ := initial p.prior q.prior aa bb sp env other tick lx ly
  cases res with
  | none =>
    refine ⟨_,none,s,t,?_,.exit a,.exit b,?_⟩
    · simp only [FirstCoset.History.length,List.length_nil,FirstCoset.total]
      exact Nat.add_le_add n (Nat.zero_le _)
    · simpa only [FirstCoset.History.events,List.append_nil] using together
  | some ys =>
    obtain ⟨_,_,_,_,va,vb⟩ := together
    have st : (stack u).body = (stack w).body := by simp only [stack,Stack.body,sp]
    obtain ⟨left⟩ := p.access a
    obtain ⟨right⟩ := q.access b
    have top := a.complete.sp.trans (st.trans b.complete.sp.symm)
    obtain ⟨xs,log,j,f,one,two,tail⟩ := turnPair aa.turns aa.text left right
      (aa.shift a left) (bb.shift b right) a.complete.toData b.complete.toData top va.rights vb.rights env other
      (tick + (nativeEvents history.events).length) va.live vb.live
    refine ⟨_,some ys,j,f,?_,.step a left one (CosetPhase.afterShift a.complete one),
      .step b right two (CosetPhase.afterShift b.complete two),?_⟩
    · simp only [FirstCoset.History.length,FirstCoset.total]
      exact Nat.add_le_add n (Nat.add_le_add one.count one.cost)
    · simp only [FirstCoset.History.events,nativeEvents,List.map_append]
      have more := Together.append va vb tail
      simpa only [nativeEvents,List.map_append] using more

#print axioms shift
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Native
