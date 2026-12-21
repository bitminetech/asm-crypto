import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRandomRound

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

open Crypto.Kzg.FrMul.RISCV64 (Invocation)
open Crypto.Baseline (Region)
open Crypto.Kzg.BatchImages.Workspace (Ready)
variable {child : Extension ctx} {v : Input} {r : Region} {p : Bool} {i : Nat}

inductive Multiplying (ctx : Context) (env : Ambient ctx.parent) :
    Nat → Machine → CPU → Log → Machine → CPU → Prop where
  | mul {i m x e n y} (p : Bool) (c : Invocation (WeightStage.target ctx p))
      (serial : Multiply.Run c e) (run : StagesRun env i m x (nativeEvents e) n y) :
      Multiplying ctx env i m x (nativeEvents e) n y

theorem multiply {c : Invocation (WeightStage.target ctx p)}
    (accept : Contains child (Multiplying ctx)) (g : Rights ctx c.cpu)
    (run : Multiply.Run c ops) :
    Flow ctx child c.cpu (nativeEvents ops) (Multiply.out c.cpu) := by
  have image : TextImage Crypto.Kzg.FrMul.riscvInstructions (WeightStage.target ctx p) c.cpu :=
    ⟨c.code,c.executable⟩
  have path := Walk.poly image (Crypto.Kzg.Challenge.RISCV64.Code.verified .linuxProbe .multiply) run.path
  have h := Crypto.Kzg.FrMul.RISCV64.result_from_agreement c run.path
    (Crypto.RISCV64.BorrowAgreement.refl _ _)
  exact .walk g ⟨h.saved 3 (by decide),h.saved 4 (by decide)⟩ path (fun env {_ _ _ _ _} way => accept env (.mul p c run way))

theorem jumpWeight {n : Nat} (g : Rights ctx s) (h : WeightStage.Exit ctx r n i p s) :
    Flow ctx child s (nativeEvents (WeightStage.jumpLog p s)) (WeightStage.next p s) := by
  cases p
  · have reload := Flow.wrapper (child := child) g (h.reload rfl).run
    have jump := Flow.wrapper (child := child) reload.next h.jump.run
    simpa only [WeightStage.jumpLog,WeightStage.loadLog,Bool.false_eq_true,if_false,
      nativeEvents,List.map_append] using reload.append jump
  · exact .wrapper g h.jump.run

#print axioms jumpWeight

theorem weights {tr : WeightStage.Trace}
    (accept : Contains child (Multiplying ctx)) (g : Rights ctx s)
    (run : WeightStage.Run ctx v r p i s tr t) :
    Flow ctx child s (nativeEvents tr.observations) t := by
  induction run with
  | stop _ guard => exact .wrapper g guard.run
  | more turn _ ih =>
    cases turn with
    | mk _ guard site walk exit =>
      have front := Flow.wrapper (child := child) g guard.run
      have setup := Flow.wrapper (child := child) front.next site.enter.1
      have mul := multiply (p := p) accept setup.next walk
      have back := jumpWeight (child := child) mul.next exit
      simpa only [WeightStage.Trace.observations,nativeEvents,List.map_append] using
        (((front.append setup).append mul).append back).append (ih back.next)

theorem seed {tr : Seed.Trace} {a : Batch}
    (accept : Contains child (Multiplying ctx)) (g : Rights ctx s)
    (run : Seed.Run ctx v r a s tr t) :
    Flow ctx child s (nativeEvents tr.observations) t := by
  cases run with
  | empty _ guard _ => exact .wrapper g guard.run
  | filled _ guard copy loop =>
    have front := Flow.wrapper (child := child) g guard.run
    have init := Flow.wrapper (child := child) front.next copy.run
    simpa only [Seed.Trace.observations,nativeEvents,List.map_append] using
      (front.append init).append (weights accept init.next loop.run)

#print axioms multiply
#print axioms weights
#print axioms seed
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native
