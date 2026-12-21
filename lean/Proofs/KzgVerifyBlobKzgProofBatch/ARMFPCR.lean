import Proofs.KzgVerifyBlobKzgProofBatch.ARMCallee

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

private theorem scalarFrame {α : Type} {image : α → Arm64.Program}
    {env : BorrowEnvironment ctx.parent (fun _ => True)} {tick : Nat} {x y : Machine}
    (run : FramedSchedule image env modelStep (modelEnvironment env) tick x e y) :
    y.fpcr = x.fpcr :=
  run.preservesFPCR (step := modelStep) (advance := modelEnvironment env)
    (fun _ _ _ _ step => by rw [show _ = _ from step])
    (fun _ _ => rfl)

theorem Callee.preservesFPCR {env : BorrowEnvironment ctx.parent (fun _ => True)}
    {tick : Nat} {x y : Machine} (run : Callee ctx env tick x e y) :
    y.fpcr = x.fpcr := by
  cases run <;> rename_i call <;> cases call
  all_goals
    first
    | rename_i ran
      exact scalarFrame (ctx := ctx) ran
    | rename_i step
      unfold modelStep at step
      rw [step]
      rfl
    | rename_i sha
      unfold Crypto.ARM64.SHA.runScheduledFramed at sha
      obtain ⟨⟨out,trace⟩,_,eq⟩ := Option.map_eq_some_iff.mp sha
      exact (congrArg Crypto.ARM64.CallFrame.State.fpcr (Prod.mk.inj eq).1).symm

theorem Scheduled.preservesFPCR {env : BorrowEnvironment ctx.parent (fun _ => True)}
    {tick : Nat} {x y : Machine} (run : Scheduled ctx (Callee ctx) env tick x e y) :
    y.fpcr = x.fpcr := by
  induction run with
  | wrapper ran => exact scalarFrame (ctx := ctx) ran
  | call ran => exact ran.preservesFPCR
  | append _ _ left right => exact right.trans left

#print axioms Callee.preservesFPCR
#print axioms Scheduled.preservesFPCR
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native
