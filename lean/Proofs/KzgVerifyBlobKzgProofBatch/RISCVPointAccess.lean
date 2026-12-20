import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPointFront

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointFront
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)

open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open PointSetup (Kind)

def addition (packet : Bool) : Kind := if packet then .packet else .delta

variable {ctx : Context} {r : Region} {n i : Nat} {s : CPU} {p : Bool}

structure MulAccess (ctx : Context) (r : Region) (s : CPU) : Prop where
  access : Crypto.Kzg.VerifyImpl.RISCV64.Stages.MulPSite s
  extent : (Crypto.BlsG1Mul.Standard.RISCV64.entryStack s).Valid
  away : (Crypto.BlsG1Mul.Standard.RISCV64.entryStack s).Disjoint r

structure MulSetup (ctx : Context) (r : Region) (n i : Nat) (s : CPU)
    extends Front ctx r n i .mul s where
  available : MulAccess ctx r cpu

theorem MulSetup.site (h : MulSetup ctx r n i s) :
    GeneratorMul.Site ctx r h.cpu := by
  obtain ⟨_,pc,ret,src,exp,dst,_⟩ := h.enter
  have g := h.available
  exact ⟨pc,ret,src,exp,dst,g.access,g.extent,g.away⟩

#print axioms MulSetup.site

structure SumAccess (ctx : Context) (r : Region) (p : Bool) (s : CPU) : Prop where
  access : Crypto.Kzg.VerifyImpl.RISCV64.Stages.AddPSite s
  extent : (Crypto.BlsG1Add.Standard.RISCV64.stackRegion s).Valid
  away : (Crypto.BlsG1Add.Standard.RISCV64.stackRegion s).Disjoint r

structure SumSetup (ctx : Context) (r : Region) (n i : Nat) (p : Bool) (s : CPU)
    extends Front ctx r n i (addition p) s where
  available : SumAccess ctx r p cpu

theorem SumSetup.site (h : SumSetup ctx r n i p s) :
    PointAdd.Site ctx r n i p h.cpu := by
  obtain ⟨_,pc,ret,src,exp,dst,_⟩ := h.enter
  have g := h.available
  cases p <;> exact ⟨pc,ret,src,exp,dst,g.access,g.extent,g.away⟩

#print axioms SumSetup.site
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointFront
