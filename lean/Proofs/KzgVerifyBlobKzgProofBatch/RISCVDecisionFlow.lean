import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPacketFlow

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Baseline (BorrowScope Address Authority)
open Records (Context Events)
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (decodeChunk)
open Crypto.BlsG2Uncompress.RISCV64 (Walk TextImage)

open Crypto.BlsClearCofactor.RISCV64 (Ambient Live)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Log Allowed Grants)
local notation "StagesRun" => Crypto.Kzg.VerifyImpl.RISCV64.Stages.Scheduled

variable {ctx : Context} {s t u : CPU} {e f : Log} {ops : Events}

open Crypto.Baseline (Region)
open Crypto.Kzg.G1Lincomb.RISCV64 (Rom)
variable {child : Extension ctx} {r : Region} {v : Input} {cfg out : Address}

def PairCode (ctx : Context) := ∀ entry : CPU, entry.pc = (PacketFront.target ctx .check) →
  Crypto.BlsPairingCheck.RISCV64.Placement entry ctx.parent

inductive Checking (ctx : Context) (env : Ambient ctx.parent) :
    Nat → Machine → CPU → Log → Machine → CPU → Prop where
  | check {i m x e n y} (run : Crypto.BlsPairingCheck.RISCV64.SailPath env.schedule i m x e n y) :
      Checking ctx env i m x e n y

theorem pairing {tr : Pairing.Trace} (accept : Contains child (Checking ctx))
    (sites : PairCode ctx) (g : Rights ctx s) (exit : Success.Start ctx t) (h : Pairing.Run ctx r cfg out s tr t) :
    Flow ctx child s tr.observations t := by
  cases h with
  | @mk body _ site path answer _ =>
    have front := Flow.wrapper (child := child) g site.enter.1
    have inner : Flow ctx child site.cpu body t := by
      refine ⟨⟨answer.platform.1,answer.platform.2⟩,⟨front.next.perm.keep (funext path.permissions),exit.profile,exit.code.bytes,?_⟩,?_⟩
      · rw [Arm64.Memory.canExec,Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm path.permissions]
        exact front.next.text.executable
      intro env tick m x live
      obtain ⟨n,y,way,state,sys,agree⟩ := path.sail (sites site.cpu site.enter.2.1)
        env.schedule tick live.agree live.board live.state
      exact ⟨n,y,.call (accept env (.check way)),⟨live.board.of_system sys,state,agree⟩,sys,path.rights⟩
    exact front.append inner

theorem decision {tr : Decision.Trace} {a : Batch} {rom : Rom}
    (mul : Contains child (Multiplying ctx)) (combine : Contains child (Combining ctx))
    (prep : Contains child (Preparing ctx)) (point : Contains child (PointWork ctx))
    (flip : Contains child (Flipping ctx)) (check : Contains child (Checking ctx))
    (sites : PairCode ctx) (ready : Crypto.Kzg.BatchImages.Workspace.Ready r v.capacity v.blobs.size)
    (g : Rights ctx s) (exit : Success.Start ctx t) (h : Decision.Run ctx rom v r cfg out a s tr t) :
    Flow ctx child s tr.observations t := by
  cases h with
  | mk sums build last =>
    have first := accumulate mul combine prep point ready g sums
    have mid := packet flip point first.next build
    exact (first.append mid).append (pairing check sites mid.next exit last)

#print axioms pairing
#print axioms decision
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native
