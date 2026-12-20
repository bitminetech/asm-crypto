import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointFront

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointFront
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Imported (BorrowEnvironment)


open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open PointSetup (Kind)

def addition (packet : Bool) : Kind := if packet then .packet else .delta

variable {ctx : Context} {r : Region} {n i : Nat} {s : State} {p : Bool}

structure MulAccess (ctx : Context) (r : Region) (s : State) : Prop where
  access : Crypto.Kzg.VerifyImpl.ARM64.Stages.MulPSite (GeneratorMul.target ctx) s
  extent : (Crypto.BlsG1Mul.ARM64.Standard.outerStack s).Valid
  away : (Crypto.BlsG1Mul.ARM64.Standard.outerStack s).Disjoint r

structure MulSetup (ctx : Context) (r : Region) (n i : Nat) (s : State)
    extends Front ctx r n i .mul s where
  available : MulAccess ctx r cpu

theorem MulSetup.site (h : MulSetup ctx r n i s) :
    GeneratorMul.Site ctx r h.cpu := by
  obtain ⟨_,pc,ret,src,exp,dst,_,live⟩ := h.enter
  have g := h.available
  exact ⟨pc,ret,src,exp,dst,g.access,g.extent,g.away,live⟩

#print axioms MulSetup.site

structure SumAccess (ctx : Context) (r : Region) (p : Bool) (s : State) : Prop where
  access : Crypto.Kzg.VerifyImpl.ARM64.Stages.AddPSite (PointAdd.target ctx p) s
  extent : (Crypto.BlsG1Add.Standard.ARM64.stackRegion s).Valid
  away : (Crypto.BlsG1Add.Standard.ARM64.stackRegion s).Disjoint r

structure SumSetup (ctx : Context) (r : Region) (n i : Nat) (p : Bool) (s : State)
    extends Front ctx r n i (addition p) s where
  available : SumAccess ctx r p cpu

theorem SumSetup.site (h : SumSetup ctx r n i p s) :
    PointAdd.Site ctx r n i p h.cpu := by
  obtain ⟨_,pc,ret,src,exp,dst,_,live⟩ := h.enter
  have g := h.available
  cases p <;> exact ⟨pc,ret,src,exp,dst,g.access,g.extent,g.away,live⟩

#print axioms SumSetup.site
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointFront
