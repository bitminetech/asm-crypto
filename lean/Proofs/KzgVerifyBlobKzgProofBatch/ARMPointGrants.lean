import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointReturn

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointFront
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Arm64 (State)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {caller s t u f z : State}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
open Crypto.Kzg.G1Lincomb.ARM64 (Rom)
open LinearArgs (ops offset call written)
variable {p : Bool} {j : Linear} {rom : Rom}
open Initialize (Columns)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Tail (Held Passed)
open PointSetup (Kind)
open Differences (multiple)
variable {kind : Kind} {tr : Trace}

structure Access (ctx : Context) (kind : Kind) (s : State) : Prop extends Records.Installed ctx s where
  read : PointSetup.Granted kind s

def Access.front (g : Access ctx kind s)
    (d : Tail.Current l v caller s) (k : kind ≠ .packet)
    (idx : kind = .delta → s.readReg64 .x26 = BitVec.ofNat 64 i)
    (pos : s.pc = ctx.base + BitVec.ofNat 64 (PointSetup.offset kind)) (live : s.status = .Running) :
    Front ctx (l.scratch v) v.blobs.size i kind s := by
  refine ⟨⟨idx,?_,fun _ => d.columns.differences,
    fun _ => d.ptr,fun h => (k h).elim,fun h => (k h).elim,
    g.read,g.profile,pos,g.code,live⟩,entry ctx kind s,rfl⟩
  · intro _
    have col := d.cg
    rw [BitVec.add_zero] at col
    exact col

def MulGrant (ctx : Context) (s : State) : Prop :=
  Crypto.Kzg.VerifyImpl.ARM64.Stages.MulPSite (GeneratorMul.target ctx) s

theorem MulGrant.available (grant : MulGrant ctx s)
    (eq : s.sp = (frame caller).child) (space : Caller.Space l v (frame caller)) :
    MulAccess ctx (l.scratch v) s := by
  have fits : 1952 ≤ (frame caller).depth := by change 1952 ≤ 3856;decide
  have size : 1952 ≤ 1952 + (frame caller).link := by change 1952 ≤ 1952 + 0;decide
  have extent : (⟨s.sp - 1952#64,1952⟩ : Region).Valid := by
    rw [eq]
    exact Caller.wideValid space.room fits size
  have away : (⟨s.sp - 1952#64,1952⟩ : Region).Disjoint (l.scratch v) := by
    rw [eq]
    exact space.scratchChild fits
  exact ⟨grant,extent,away⟩

def SumGrant (ctx : Context) (p : Bool) (s : State) : Prop :=
  Crypto.Kzg.VerifyImpl.ARM64.Stages.AddPSite (PointAdd.target ctx p) s

theorem SumGrant.available (grant : SumGrant ctx p s)
    (eq : s.sp = (frame caller).child) (space : Caller.Space l v (frame caller)) :
    SumAccess ctx (l.scratch v) p s := by
  have fits : 1424 ≤ (frame caller).depth := by change 1424 ≤ 3856;decide
  have size : 1424 ≤ 1424 + (frame caller).link := by change 1424 ≤ 1424 + 0;decide
  have extent : (⟨s.sp - 1424#64,1424⟩ : Region).Valid := by
    rw [eq]
    exact Caller.wideValid space.room fits size
  have away : (⟨s.sp - 1424#64,1424⟩ : Region).Disjoint (l.scratch v) := by
    rw [eq]
    exact space.scratchChild fits
  exact ⟨grant,extent,away⟩

#print axioms Access.front
#print axioms MulGrant.available
#print axioms SumGrant.available
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointFront
