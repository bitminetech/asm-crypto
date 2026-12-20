import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPointReturn

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointFront
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Crypto.RISCV64 (CPU)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {caller s t u f z : CPU}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
open Crypto.Kzg.G1Lincomb.RISCV64 (Rom)
open LinearArgs (ops offset call written)
variable {p : Bool} {j : Linear} {rom : Rom}
open Initialize (Columns)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Tail (Held Passed)
open PointSetup (Kind)
open Differences (multiple)
variable {kind : Kind} {tr : Trace}

structure Access (ctx : Context) (kind : Kind) (s : CPU) : Prop extends Records.Installed ctx s where
  read : Crypto.AES128CTR.RISCV64.DataGrants ((PointSetup.ops kind).map Crypto.AES128CTR.RISCV64.Op.core) s

def Access.front (g : Access ctx kind s)
    (d : Tail.Current l v caller s) (k : kind ≠ .packet)
    (idx : kind = .delta → s.reg 24 = BitVec.ofNat 64 i)
    (pos : s.pc = ctx.base + BitVec.ofNat 64 (PointSetup.offset kind)) :
    Front ctx (l.scratch v) v.blobs.size i kind s := by
  refine ⟨⟨idx,fun _ => d.cg,fun _ => d.columns.differences,
    fun _ => d.ptr,fun h => (k h).elim,fun h => (k h).elim,
    g.profile,pos,g.code,g.entry,g.read⟩,entry ctx kind s,rfl⟩

def MulGrant (_ctx : Context) (s : CPU) : Prop :=
  Crypto.Kzg.VerifyImpl.RISCV64.Stages.MulPSite s

theorem MulGrant.available (grant : MulGrant ctx s)
    (eq : s.reg 2 = (frame caller).child) (space : Caller.Space l v (frame caller)) :
    MulAccess ctx (l.scratch v) s := by
  have fits : 2048 ≤ (frame caller).depth := by change 2048 ≤ 3904;decide
  have size : 2048 ≤ 2048 + (frame caller).link := by change 2048 ≤ 2048 + 0;decide
  have extent : (⟨s.reg 2 - 2048#64,2048⟩ : Region).Valid := by
    rw [eq]
    exact Caller.wideValid space.room fits size
  have away : (⟨s.reg 2 - 2048#64,2048⟩ : Region).Disjoint (l.scratch v) := by
    rw [eq]
    exact space.scratchChild fits
  exact ⟨grant,extent,away⟩

def SumGrant (_ctx : Context) (_p : Bool) (s : CPU) : Prop :=
  Crypto.Kzg.VerifyImpl.RISCV64.Stages.AddPSite s

theorem SumGrant.available (grant : SumGrant ctx p s)
    (eq : s.reg 2 = (frame caller).child) (space : Caller.Space l v (frame caller)) :
    SumAccess ctx (l.scratch v) p s := by
  have fits : 1504 ≤ (frame caller).depth := by change 1504 ≤ 3904;decide
  have size : 1504 ≤ 1504 + (frame caller).link := by change 1504 ≤ 1504 + 0;decide
  have extent : (⟨s.reg 2 - 1504#64,1504⟩ : Region).Valid := by
    rw [eq]
    exact Caller.wideValid space.room fits size
  have away : (⟨s.reg 2 - 1504#64,1504⟩ : Region).Disjoint (l.scratch v) := by
    rw [eq]
    exact space.scratchChild fits
  exact ⟨grant,extent,away⟩

#print axioms Access.front
#print axioms MulGrant.available
#print axioms SumGrant.available
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointFront
