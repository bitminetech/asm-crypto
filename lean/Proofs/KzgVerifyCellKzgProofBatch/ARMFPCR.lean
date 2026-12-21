import Proofs.KzgVerifyCellKzgProofBatch.ARMJourneyResult
import Proofs.KzgVerifyCellKzgProofBatch.ARMBodyFlow

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 7000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Native
open Crypto.ARM64.Imported (InstructionObservation)
open Arm64 (State)
open Entrance.Blocks (Path)
open EthLib.Cryptography.Kzg (KZGProof CosetEvals)
open Table (Prefix)
open Validation (rows journal)

variable {ctx : Context} {child : Extension ctx} {s t u w : State} {v : Input} {l : Layout}
    {p : Prefix} {ys : List CosetEvals} {ps : List KZGProof}


open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment)
open Crypto.Kzg.VerifyImpl.ARM64.Stages (Fixed)
open Entrance
local notation "Machine" => Crypto.ARM64.CallFrame.State
variable {e f d : Log} {i : Nat}
variable {img : Crypto.Kzg.CellChallenge.ARM64.Image}
private theorem scalarFrame {α : Type} {image : α → Arm64.Program}
    {env : BorrowEnvironment ctx.parent (fun _ => True)} {tick : Nat} {x y : Machine}
    (run : FramedSchedule image env modelStep (modelEnvironment env) tick x e y) :
    y.fpcr = x.fpcr :=
  run.preservesFPCR (step := modelStep) (advance := modelEnvironment env)
    (fun _ _ _ _ step => by rw [show _ = _ from step])
    (fun _ _ => rfl)

theorem Callee.preservesFPCR {env : BorrowEnvironment ctx.parent (fun _ => True)}
    {tick : Nat} {x y : Machine} (run : Callee ctx img env tick x e y) :
    y.fpcr = x.fpcr := by
  cases run <;> rename_i call <;> cases call
  all_goals
    first
    | rename_i ran
      exact scalarFrame (ctx := ctx) ran
    | rename_i sha
      unfold Crypto.ARM64.SHA.runScheduledFramed at sha
      obtain ⟨⟨out,trace⟩,_,eq⟩ := Option.map_eq_some_iff.mp sha
      exact (congrArg Crypto.ARM64.CallFrame.State.fpcr (Prod.mk.inj eq).1).symm

theorem Scheduled.preservesFPCR {env : BorrowEnvironment ctx.parent (fun _ => True)}
    {tick : Nat} {x y : Machine} (run : Scheduled ctx (Callee ctx img) env tick x e y) :
    y.fpcr = x.fpcr := by
  induction run with
  | wrapper ran => exact scalarFrame (ctx := ctx) ran
  | call ran => exact ran.preservesFPCR
  | append _ _ left right => exact right.trans left


#print axioms Callee.preservesFPCR
#print axioms Scheduled.preservesFPCR
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Native
