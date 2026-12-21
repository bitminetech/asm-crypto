import Proofs.KzgRecoverCellsAndKzgProofs.ARMCallee

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 7000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Native
open Crypto.ARM64.Imported (InstructionObservation)
open Arm64 (State)
variable {ctx : Context}

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment)
open Crypto.Kzg.VerifyImpl.ARM64.Stages (Fixed)
open Entrance
local notation "Machine" => Crypto.ARM64.CallFrame.State
variable {e f d : Log} {i : Nat}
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
    rename_i ran
    exact scalarFrame (ctx := ctx) ran

theorem Scheduled.preservesFPCR {env : BorrowEnvironment ctx.parent (fun _ => True)}
    {tick : Nat} {x y : Machine} (run : Scheduled ctx (Callee ctx) env tick x e y) :
    y.fpcr = x.fpcr := by
  induction run with
  | wrapper ran => exact scalarFrame (ctx := ctx) ran
  | call ran => exact ran.preservesFPCR
  | append _ _ left right => exact right.trans left


#print axioms Callee.preservesFPCR
#print axioms Scheduled.preservesFPCR
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Native
