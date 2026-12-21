import Proofs.KzgVerifyCellKzgProofBatch.ARMIntegrateLoop
import Proofs.KzgVerifyCellKzgProofBatch.ARMInnerFlow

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

theorem coefficients (mul : Contains child (Multiplying ctx)) (add : Contains child (Adding ctx))
    (g : Rights ctx s) (run : Integrate.InnerRun ctx.place l v p a poly u i s e t) :
    Flow ctx child s e t := by
  obtain ⟨_,_,_,_,_,_,rfl,head,_,reach,_,tail,_,rfl⟩ := run.ran
  have first := Flow.wrapper (child := child) g head
  have middle := first.append (updates mul add first.next reach)
  exact middle.append (.wrapper middle.next tail)

theorem row
    (mul : Contains child (Multiplying ctx)) (add : Contains child (Adding ctx))
    (interp : Contains child (Interpolating ctx)) (g : Rights ctx s)
    (run : Integrate.RowRun protect ctx.place l v p a poly u i s e t) :
    Flow ctx child s e t := by
  obtain ⟨_,r,_,_,_,_,rfl,_,step,work⟩ := run.ran
  have first := Flow.wrapper (child := child) g step.path
  have middle := first.append (interpolation interp first.next step.child)
  exact middle.append (coefficients mul add middle.next work)

theorem completedRows
    (mul : Contains child (Multiplying ctx)) (add : Contains child (Adding ctx))
    (interp : Contains child (Interpolating ctx)) (g : Rights ctx s)
    (run : Integrate.History protect ctx.place l v p a poly u s i t e) :
    Flow ctx child s e t := by
  induction run with
  | start => exact .nil g
  | step _ next ih => exact ih.append (row mul add interp ih.next next)

theorem integrate
    (mul : Contains child (Multiplying ctx)) (add : Contains child (Adding ctx))
    (interp : Contains child (Interpolating ctx)) (g : Rights ctx s)
    (run : Integrate.Loop protect ctx.place l v p a poly u s e t) :
    Flow ctx child s e t := by
  cases run with
  | finish reach last _ =>
    have path := completedRows mul add interp g reach
    exact path.append (.wrapper path.next last)

#print axioms coefficients
#print axioms row
#print axioms completedRows
#print axioms integrate
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Native
