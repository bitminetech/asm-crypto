import Proofs.BlsPairingCheck.RISCVSchedule
import Proofs.BlsPairingCheck.RISCVPermissions
import Proofs.KzgVerifyCellKzgProofBatch.RISCVPacketFlow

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

open Entrance.Packing
open Crypto.Kzg.G1Fft.RISCV64.Session
open Crypto.BlsG2Uncompress.RISCV64 (PolyImage neg_path_walk)
variable {addr : Address} {xs ys' : Events}
variable {q : Address} {last : Bool}


inductive Checking (ctx : Context) (env : Ambient ctx.parent) :
    Nat → Machine → CPU → Log → Machine → CPU → Prop where
  | check {i m x e n y} (run : Crypto.BlsPairingCheck.RISCV64.SailPath env.schedule i m x e n y) :
      Checking ctx env i m x e n y

theorem pairing (point : Contains child (PointWork ctx)) (accept : Contains child (Checking ctx))
    (g : Rights ctx s) (exit : Entrance.Epilogue.Ready ctx.place t)
    (h : Complete ctx.parent ctx.place l v u s e t) : Flow ctx child s e t := by
  cases h with
  | @mk xs log b z site r args covered scope path result allowed bound =>
    have begin := packet point g r
    have front := Flow.wrapper (child := child) begin.next args.here.path
    rw [← args.cpu] at front
    have inner : Flow ctx child site.cpu log t := by
      have placed := site.placed
      unfold Finish.Call.Run at path
      rw [scope] at path placed allowed
      have perm := funext path.permissions
      refine ⟨⟨result.platform.1,result.platform.2⟩,
        ⟨perm.trans front.next.domain,front.next.perm.keep perm,exit.image.1.bytes,?_⟩,?_⟩
      · rw [Arm64.Memory.canExec,Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm path.permissions]
        exact front.next.text.executable
      intro env tick m x live
      obtain ⟨n,y,way,state,sys,agree⟩ := path.sail placed env.schedule tick live.agree live.board live.state
      exact ⟨n,y,.call (accept env (.check way)),⟨live.board.of_system sys,state,agree⟩,sys,allowed⟩
    simpa only [nativeEvents,List.map_append] using (begin.append front).append inner

#print axioms pairing
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
