import Proofs.KzgVerifyBlobKzgProofBatch.ARMRandomRound

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Baseline (BorrowScope Address Authority)
open Records (Context Events)
open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)
open Crypto.BlsG1Mul.ARM64.Standard (scheduled_owned)

local notation "Machine" => Crypto.ARM64.CallFrame.State


variable {ctx : Context} {s t u : State} {e f : Log} {ops : Events}

open Crypto.Kzg.FrMul.ARM64 (Invocation program)
open Crypto.Baseline (Region)
open Crypto.Kzg.BatchImages.Workspace (Ready)
variable {child : Extension ctx} {v : Input} {r : Region} {p : Bool} {i : Nat}

inductive Multiplying (ctx : Context) (env : BorrowEnvironment ctx.parent (fun _ => True)) :
    Nat → Machine → Log → Machine → Prop where
  | mul {i x e y} (p : Bool)
      (run : FramedSchedule (fun _ : Unit => Crypto.Kzg.FrMul.ARM64.program (WeightStage.target ctx p))
        env modelStep (modelEnvironment env) i x e y) : Multiplying ctx env i x e y

theorem multiply {c : Invocation (WeightStage.target ctx p)}
    (accept : Contains child (Multiplying ctx)) (g : Rights ctx c.cpu)
    (run : Multiply.Run c ops) :
    Flow ctx child c.cpu ops (Multiply.out c.cpu) := by
  have path := Crypto.ARM64.Linked.replay_linked
    (imageAt := fun _ : Unit => Crypto.Kzg.FrMul.ARM64.program (WeightStage.target ctx p)) (routine := ()) run.path
    (Crypto.Poly1305.ARM64.checkStraightLine_permitted Crypto.Kzg.FrMul.ARM64.verified_code.2)
  have fixed : Crypto.AES128CTR.ARM64.RegisterFrame Crypto.AES128CTR.ARM64.nativeSaved
      c.cpu (Multiply.out c.cpu) :=
    Crypto.AES128CTR.ARM64.decoded_register_frame _ Crypto.Kzg.FrMul.ARM64.code c.cpu (by decide +kernel)
  exact .linked g (.frame fixed (by decide)) path (fun env {_ _ _} way => accept env (.mul p way))

theorem weights {tr : WeightStage.Trace}
    (accept : Contains child (Multiplying ctx)) (g : Rights ctx s)
    (run : WeightStage.Run ctx v r p i s tr t) :
    Flow ctx child s tr.observations t := by
  induction run with
  | stop _ guard => exact .wrapper g guard.run
  | more turn _ ih =>
    cases turn with
    | mk _ guard site walk exit =>
      have front := Flow.wrapper (child := child) g guard.run
      have setup := Flow.wrapper (child := child) front.next site.enter.1
      have mul := multiply (p := p) accept setup.next walk
      have back := Flow.wrapper (child := child) mul.next exit.jump.run
      exact (((front.append setup).append mul).append back).append (ih back.next)

theorem seed {tr : Seed.Trace} {a : Batch}
    (accept : Contains child (Multiplying ctx)) (ready : Crypto.Kzg.BatchImages.Workspace.Ready r v.capacity v.blobs.size) (g : Rights ctx s)
    (run : Seed.Run ctx v r a s tr t) :
    Flow ctx child s tr.observations t := by
  cases run with
  | empty _ guard _ => exact .wrapper g guard.run
  | filled pos guard copy loop =>
    have front := Flow.wrapper (child := child) g guard.run
    have init := Flow.wrapper (child := child) front.next (copy.run ready pos)
    exact (front.append init).append (weights accept init.next loop.run)

#print axioms multiply
#print axioms weights
#print axioms seed
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native
