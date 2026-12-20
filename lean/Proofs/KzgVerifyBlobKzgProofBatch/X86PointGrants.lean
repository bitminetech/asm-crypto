import Proofs.KzgVerifyBlobKzgProofBatch.X86PointReturn

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PointFront
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open X86
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {caller s t u f z : Cpu}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
open Crypto.Kzg.G1Lincomb.X86_64 (Rom)
open LinearArgs (ops offset call written)
variable {p : Bool} {j : Linear} {rom : Rom}
open Initialize (Columns)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Tail (Held Passed)
open PointSetup (Kind)
open Differences (multiple)
variable {kind : Kind} {tr : Trace}

structure Access (ctx : Context) (kind : Kind) (s : Cpu) : Prop extends Records.Installed ctx s where
  ready : Crypto.Kzg.CellChallenge.X86_64.Ready ctx.auth s (PointSetup.ops kind)
  can : canonical (target ctx kind) = true
  push : Crypto.HMACSHA256.X86_64.PermittedAccesses ctx.auth
    (Crypto.ChaCha20.X86_64.execute (PointSetup.ops kind) s)
    (Calls.call ctx.profile (PointSetup.call kind)) (Calls.callPush s)

def Access.front (g : Access ctx kind s)
    (d : Tail.Current l v caller s) (space : Caller.Space l v (frame caller)) (k : kind ≠ .packet)
    (idx : kind = .delta → Loops.index s = BitVec.ofNat 64 i)
    (pos : s.rip = ctx.base + BitVec.ofNat 64 (PointSetup.offset kind)) (live : s.ms = none) :
    Front ctx (l.scratch v) v.blobs.size i kind s := by
  refine ⟨⟨idx,?_,fun _ => d.columns.differences,
    d.scratch,fun h => (k h).elim,g.profile,pos,g.code,g.entry,live,g.ready,g.can,g.push,?_,?_⟩,entry ctx kind s,rfl⟩
  · intro _
    have col := d.cg
    rw [BitVec.add_zero] at col
    exact col
  · rw [PointArgs.sp,d.stack]
    exact space.link
  · rw [PointArgs.sp,d.stack]
    exact space.linkScratch

def MulGrant (ctx : Context) (s : Cpu) : Prop :=
  if ctx.adx then Crypto.Kzg.VerifyImpl.X86_64.Stages.ADX.MulPSite (GeneratorMul.target ctx) ctx.auth s
  else Crypto.Kzg.VerifyImpl.X86_64.Stages.Scalar.MulPSite (GeneratorMul.target ctx) ctx.auth s

theorem MulGrant.available (grant : MulGrant ctx s)
    (eq : s.regs.get .rsp = (frame caller).child) (space : Caller.Space l v (frame caller)) :
    MulAccess ctx (l.scratch v) s := by
  have fits : 1880 ≤ (frame caller).depth := by change 1880 ≤ 3688;decide
  have size : 1888 ≤ 1880 + (frame caller).link := by change 1888 ≤ 1880 + 8;decide
  have extent : (⟨s.regs.get .rsp - 1880#64,1888⟩ : Region).Valid := by
    rw [eq]
    exact Caller.wideValid space.room fits size
  have away : (⟨s.regs.get .rsp - 1880#64,1880⟩ : Region).Disjoint (l.scratch v) := by
    rw [eq]
    exact space.scratchChild fits
  have far : (l.scratch v).Disjoint ⟨s.regs.get .rsp,8⟩ := by
    rw [eq]
    exact fun q hit => space.linkScratch q ⟨hit.2,hit.1⟩
  unfold MulGrant at grant
  unfold MulAccess
  split <;> rename_i flag
  · rw [if_pos flag] at grant
    exact ⟨grant,extent,away,far⟩
  · rw [if_neg flag] at grant
    exact ⟨grant,extent,away,far⟩

def SumGrant (ctx : Context) (p : Bool) (s : Cpu) : Prop :=
  if ctx.adx then Crypto.Kzg.VerifyImpl.X86_64.Stages.ADX.AddPSite (PointAdd.target ctx p) ctx.auth s
  else Crypto.Kzg.VerifyImpl.X86_64.Stages.Scalar.AddPSite (PointAdd.target ctx p) ctx.auth s

theorem SumGrant.available (grant : SumGrant ctx p s)
    (eq : s.regs.get .rsp = (frame caller).child) (space : Caller.Space l v (frame caller)) :
    SumAccess ctx (l.scratch v) p s := by
  have fits : 1384 ≤ (frame caller).depth := by change 1384 ≤ 3688;decide
  have size : 1384 ≤ 1384 + (frame caller).link := by change 1384 ≤ 1384 + 8;decide
  have extent : (⟨s.regs.get .rsp - 1384#64,1384⟩ : Region).Valid := by
    rw [eq]
    exact Caller.wideValid space.room fits size
  have away : (⟨s.regs.get .rsp - 1384#64,1384⟩ : Region).Disjoint (l.scratch v) := by
    rw [eq]
    exact space.scratchChild fits
  have far : (l.scratch v).Disjoint ⟨s.regs.get .rsp,8⟩ := by
    rw [eq]
    exact fun q hit => space.linkScratch q ⟨hit.2,hit.1⟩
  have ok : (⟨s.regs.get .rsp,8⟩ : Region).Valid := by rw [eq];exact space.link
  have disj : (⟨s.regs.get .rsp - 1384#64,1384⟩ : Region).Disjoint ⟨s.regs.get .rsp,8⟩ := by
    rw [eq]
    have endAt := Crypto.HMACSHA256.frame_base_end (frame caller).child 1384
      (fits.trans (Crypto.BlsMillerLoop.Stack.available space.room))
    intro q hit
    have lower : (frame caller).child.toNat ≤ q.toNat := hit.2.1
    have upper : q.toNat < ((frame caller).child - BitVec.ofNat 64 1384).toNat + 1384 := hit.1.2
    omega
  unfold SumGrant at grant
  unfold SumAccess
  split <;> rename_i flag
  · rw [if_pos flag] at grant
    exact ⟨grant,extent,away,ok,far,disj⟩
  · rw [if_neg flag] at grant
    exact ⟨grant,extent,away,ok,far,disj⟩

#print axioms Access.front
#print axioms MulGrant.available
#print axioms SumGrant.available
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PointFront
