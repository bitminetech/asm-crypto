import Proofs.KzgFrPow.ARMRegisters
import Proofs.KzgVerifyCellKzgProofBatch.ARMScaleRun
import Proofs.KzgVerifyCellKzgProofBatch.ARMEvaluationFlow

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

open EthLib.Cryptography.Bls (Fr)
variable {a : Values} {poly : Array CosetEvals} {protect : Crypto.Baseline.Address → Prop}

inductive Exponentiating (ctx : Context) (env : BorrowEnvironment ctx.parent (fun _ => True)) :
    Nat → Machine → Log → Machine → Prop where
  | pow {i x e y} (run : FramedSchedule (Crypto.Kzg.FrPow.ARM64.imageAt (Scale.powBase ctx.place))
      env modelStep (modelEnvironment env) i x e y) : Exponentiating ctx env i x e y

theorem scaleTurn (pow : Contains child (Exponentiating ctx)) (mul : Contains child (Multiplying ctx))
    (g : Rights ctx s) (r : Scale.Turn ctx.place l v p a poly u i s e) :
    Flow ctx child s e (Scale.next ctx.place s) := by
  obtain ⟨_,_,_,_,_,_,rfl,head,power,mid,product,tail⟩ := r.ran
  have first := Flow.wrapper (child := child) g head
  have second := first.append (.linked first.next
    (.frame (Crypto.Kzg.FrPow.ARM64.path_keeps power.path) (by decide)) power.path
    (fun env {_ _ _} way => .call (pow env (.pow way))))
  have args := second.append (.wrapper second.next mid)
  have work := args.append (multiplyAt mul args.next r.site.machine product)
  exact work.append (.wrapper work.next tail)

theorem scaleHistory (pow : Contains child (Exponentiating ctx)) (mul : Contains child (Multiplying ctx))
    (g : Rights ctx s) (r : Scale.History ctx.place l v p a poly u s i t e) :
    Flow ctx child s e t := by
  induction r with
  | start => exact .nil g
  | step _ step ih => exact ih.append (scaleTurn pow mul ih.next step)

theorem scale (pow : Contains child (Exponentiating ctx)) (mul : Contains child (Multiplying ctx))
    (g : Rights ctx s) (r : Scale.Execution ctx.place l v p a poly u s e t) :
    Flow ctx child s e t := by
  obtain ⟨_,_,rfl,head,_,loop⟩ := r.ran
  have first := Flow.wrapper (child := child) g head
  cases loop with
  | finish reach last _ =>
    have work := scaleHistory pow mul first.next reach
    exact first.append (work.append (.wrapper work.next last))

#print axioms scaleTurn
#print axioms scaleHistory
#print axioms scale
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Native
