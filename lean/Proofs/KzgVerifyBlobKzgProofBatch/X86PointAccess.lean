import Proofs.KzgVerifyBlobKzgProofBatch.X86PointFront

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PointFront
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)


open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open PointSetup (Kind)

def addition (packet : Bool) : Kind := if packet then .packet else .delta

variable {ctx : Context} {r : Region} {n i : Nat} {s : Cpu} {p : Bool}

structure MulAccessScalar (ctx : Context) (r : Region) (s : Cpu) : Prop where
  access : Crypto.Kzg.VerifyImpl.X86_64.Stages.Scalar.MulPSite (GeneratorMul.target ctx) ctx.auth s
  extent : (Crypto.BlsG1Mul.Standard.X86_64.stackAndLink s).Valid
  away : (Crypto.BlsG1Mul.Standard.X86_64.callerOwned s).Disjoint r
  linkFar : r.Disjoint (Crypto.BlsG1Mul.Standard.X86_64.entryLink s)

structure MulAccessADX (ctx : Context) (r : Region) (s : Cpu) : Prop where
  access : Crypto.Kzg.VerifyImpl.X86_64.Stages.ADX.MulPSite (GeneratorMul.target ctx) ctx.auth s
  extent : (Crypto.BlsG1Mul.Standard.X86_64.stackAndLink s).Valid
  away : (Crypto.BlsG1Mul.Standard.X86_64.callerOwned s).Disjoint r
  linkFar : r.Disjoint (Crypto.BlsG1Mul.Standard.X86_64.entryLink s)

def MulAccess (ctx : Context) (r : Region) (s : Cpu) :=
  if ctx.adx then MulAccessADX ctx r s else MulAccessScalar ctx r s

structure MulSetup (ctx : Context) (r : Region) (n i : Nat) (s : Cpu)
    extends Front ctx r n i .mul s where
  available : MulAccess ctx r cpu

theorem MulSetup.site (h : MulSetup ctx r n i s) :
    GeneratorMul.Site ctx r h.cpu := by
  obtain ⟨_,pc,ret,src,exp,dst,_,live⟩ := h.enter
  have g := h.available
  unfold MulAccess at g
  unfold GeneratorMul.Site
  split at g <;> rename_i fast
  · rw [if_pos fast]
    exact ⟨pc,ret,src,exp,dst,g.access,g.extent,g.away,g.linkFar,live⟩
  · rw [if_neg fast]
    exact ⟨pc,ret,src,exp,dst,g.access,g.extent,g.away,g.linkFar,live⟩

#print axioms MulSetup.site

structure SumAccessScalar (ctx : Context) (r : Region) (p : Bool) (s : Cpu) : Prop where
  access : Crypto.Kzg.VerifyImpl.X86_64.Stages.Scalar.AddPSite (PointAdd.target ctx p) ctx.auth s
  extent : (Crypto.BlsG1Add.Standard.X86_64.stackRegion s).Valid
  away : (Crypto.BlsG1Add.Standard.X86_64.stackRegion s).Disjoint r
  linkValid : (Crypto.BlsG1Add.Standard.X86_64.linkRegion s).Valid
  linkFar : r.Disjoint (Crypto.BlsG1Add.Standard.X86_64.linkRegion s)
  stackLink : (Crypto.BlsG1Add.Standard.X86_64.stackRegion s).Disjoint (Crypto.BlsG1Add.Standard.X86_64.linkRegion s)

structure SumAccessADX (ctx : Context) (r : Region) (p : Bool) (s : Cpu) : Prop where
  access : Crypto.Kzg.VerifyImpl.X86_64.Stages.ADX.AddPSite (PointAdd.target ctx p) ctx.auth s
  extent : (Crypto.BlsG1Add.Standard.X86_64.ADX.stackRegion s).Valid
  away : (Crypto.BlsG1Add.Standard.X86_64.ADX.stackRegion s).Disjoint r
  linkValid : (Crypto.BlsG1Add.Standard.X86_64.ADX.linkRegion s).Valid
  linkFar : r.Disjoint (Crypto.BlsG1Add.Standard.X86_64.ADX.linkRegion s)
  stackLink : (Crypto.BlsG1Add.Standard.X86_64.ADX.stackRegion s).Disjoint (Crypto.BlsG1Add.Standard.X86_64.ADX.linkRegion s)

def SumAccess (ctx : Context) (r : Region) (p : Bool) (s : Cpu) :=
  if ctx.adx then SumAccessADX ctx r p s else SumAccessScalar ctx r p s

structure SumSetup (ctx : Context) (r : Region) (n i : Nat) (p : Bool) (s : Cpu)
    extends Front ctx r n i (addition p) s where
  available : SumAccess ctx r p cpu

theorem SumSetup.site (h : SumSetup ctx r n i p s) :
    PointAdd.Site ctx r n i p h.cpu := by
  obtain ⟨_,pc,ret,src,exp,dst,_,live⟩ := h.enter
  have g := h.available
  unfold SumAccess at g
  unfold PointAdd.Site
  split at g <;> rename_i fast
  · rw [if_pos fast]
    cases p <;> exact ⟨pc,ret,src,exp,dst,g.access,g.extent,g.away,g.linkValid,g.linkFar,g.stackLink,live⟩
  · rw [if_neg fast]
    cases p <;> exact ⟨pc,ret,src,exp,dst,g.access,g.extent,g.away,g.linkValid,g.linkFar,g.stackLink,live⟩

#print axioms SumSetup.site
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PointFront
