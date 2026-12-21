import Proofs.KzgRecoverCellsAndKzgProofs.ARMNumeratorFlow
import Proofs.KzgRecoverCellsAndKzgProofs.ARMCosetSerial

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Native
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Entrance
open EthLib.Cryptography.Kzg (CosetEvals)
open Crypto.Baseline (Address Region)
open Crypto.ARM64.Imported
local notation "Machine" => Crypto.ARM64.CallFrame.State
variable {ctx : Context} {child : Extension ctx} {s t u w z : State} {l : Layout} {v : Input}
  {ys : List CosetEvals} {xs log tr es fs : Transform.Log}

open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment)

inductive CosetCall (ctx : Context) (b : Address) (env : BorrowEnvironment ctx.parent (fun _ => True)) :
    Nat → Machine → Log → Machine → Prop where
  | run {i x e y} (path : FramedSchedule (Crypto.Kzg.CosetFft.ARM64.imageAt b)
      env modelStep (modelEnvironment env) i x e y) : CosetCall ctx b env i x e y

def Twisting (ctx : Context) (b : Transforms.Step) :=
  CosetCall ctx (Spectral.target ctx.place b)

theorem twist {b} {j : Spectral.Twisted b ctx.place s}
    (accept : Contains child (Twisting ctx b)) (g : Rights ctx s)
    (h : Spectral.Turn j xs log t) : Serial ctx child s (xs ++ log) t := by
  have first := wrap (child := child) g h.setup
  rw [← j.machine] at first
  exact join first (.linked first.next (.abi h.execution.native.result.abi) (Cosets.linked h.execution)
    (fun env {_ _ _} path => .call (accept env (.run path))))

structure PipelineAccess (ctx : Context) (child : Extension ctx) (l : Layout) (v : Input) (u : State) : Prop
    extends Arithmetic ctx child l v u where
  turns : ∀ b, Contains child (Twisting ctx b)

theorem shift {hist res} (a : PipelineAccess ctx child l v u)
    (h : FirstCoset.Reach ctx.place l v u hist res s) : Serial ctx child u hist.events s := by
  cases h with
  | exit path =>
    simpa only [FirstCoset.History.events,List.append_nil] using numerator a.toArithmetic path
  | step prior j run _ =>
    have f := numerator a.toArithmetic prior
    exact join f (twist (a.turns _) f.next run)

theorem copy {hist res} (a : PipelineAccess ctx child l v u)
    (h : SecondCopy.Reach ctx.place l v u hist res s) : Serial ctx child u hist.events s := by
  cases h with
  | exit path =>
    simpa only [SecondCopy.History.events,List.append_nil] using shift a path
  | step prior run _ =>
    have f := shift a prior
    exact join f (duplicate f.next run)

theorem denominator {hist res} (a : PipelineAccess ctx child l v u)
    (h : CosetPhase.Reach ctx.place l v u hist res s) : Serial ctx child u hist.events s := by
  cases h with
  | exit path =>
    simpa only [CosetPhase.History.events,List.append_nil] using copy a path
  | step prior j run _ =>
    have f := copy a prior
    exact join f (twist (a.turns _) f.next run)

theorem reciprocal {hist res} (a : PipelineAccess ctx child l v u)
    (h : Inverting.Reach ctx.place l v u hist res s) : Serial ctx child u hist.events s := by
  cases h with
  | exit path =>
    simpa only [Inverting.History.events,List.append_nil] using denominator a path
  | step prior j run _ =>
    have f := denominator a prior
    exact join f (invert a.inverse f.next run)

theorem division {hist res} (a : PipelineAccess ctx child l v u)
    (h : Division.Reach ctx.place l v u hist res s) : Serial ctx child u hist.events s := by
  cases h with
  | exit path =>
    simpa only [Division.History.events,PointLoop.logs,List.flatMap_nil,List.append_nil] using reciprocal a path
  | quotient prior run _ =>
    have f := reciprocal a prior
    exact join f (pointwise a.toWorking f.next run)

theorem restore {hist res} (a : PipelineAccess ctx child l v u)
    (h : Reconstruction.Reach ctx.place l v u hist res s) : Serial ctx child u hist.events s := by
  cases h with
  | exit path =>
    simpa only [Reconstruction.History.events,List.append_nil] using division a path
  | step prior j run _ =>
    have f := division a prior
    exact join f (twist (a.turns _) f.next run)

#print axioms twist
#print axioms shift
#print axioms copy
#print axioms denominator
#print axioms reciprocal
#print axioms division
#print axioms restore
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Native
