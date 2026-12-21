import Proofs.KzgRecoverCellsAndKzgProofs.X86NumeratorFlow
import Proofs.KzgRecoverCellsAndKzgProofs.X86CosetSerial

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Native
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Entrance
open EthLib.Cryptography.Kzg (CosetEvals)
open Crypto.Baseline (Address Region)
open Crypto.X86_64 (Event Environment)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
variable {ctx : Context} {child : Extension ctx} {s t u w z : Cpu} {l : Layout} {v : Input}
  {ys : List CosetEvals} {xs log tr es fs : Transform.Log}

open Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Native (Within)
def ChildArea {ctx : Context} {b} {s : Cpu} (j : Spectral.Twisted b ctx.place s) :=
  Within (Crypto.Kzg.CosetFft.X86_64.scope (Spectral.profile ctx.place)
    (Spectral.target ctx.place b) j.callee.cpu) ctx.parent

def Twisting (ctx : Context) (b : Transforms.Step) :=
  CosetCall ctx (Spectral.profile ctx.place) (Spectral.target ctx.place b)

theorem twist {b} {j : Spectral.Twisted b ctx.place s}
    (accept : Contains child (Twisting ctx b)) (within : ChildArea (ctx := ctx) j) (g : Rights ctx s)
    (h : Spectral.Turn j xs log t) : Serial ctx child s (xs ++ log) t := by
  have first := wrap (child := child) g h.setup
  rw [← j.machine] at first
  exact join first (cosetBody accept first.next within h.execution)

structure PipelineAccess (ctx : Context) (child : Extension ctx) (l : Layout) (v : Input) (u : Cpu) : Prop
    extends Arithmetic ctx child l v u where
  turns : ∀ b, Contains child (Twisting ctx b)
  shift : ∀ {s hist ys}, Numerator.Reach ctx.place l v u hist (some ys) s →
    ∀ j : Spectral.Twisted .shift ctx.place s, ChildArea (ctx := ctx) j
  denominator : ∀ {s hist ys}, SecondCopy.Reach ctx.place l v u hist (some ys) s →
    ∀ j : Spectral.Twisted .denominator ctx.place s, ChildArea (ctx := ctx) j
  restore : ∀ {s hist ys}, Division.Reach ctx.place l v u hist (some ys) s →
    ∀ j : Spectral.Twisted .restore ctx.place s, ChildArea (ctx := ctx) j

theorem shift {hist res} (a : PipelineAccess ctx child l v u)
    (h : FirstCoset.Reach ctx.place l v u hist res s) : Serial ctx child u hist.events s := by
  cases h with
  | exit path =>
    simpa only [FirstCoset.History.events,List.append_nil] using numerator a.toArithmetic path
  | step prior j run _ =>
    have f := numerator a.toArithmetic prior
    exact join f (twist (a.turns _) (a.shift prior j) f.next run)

theorem copy {hist res} (a : PipelineAccess ctx child l v u)
    (h : SecondCopy.Reach ctx.place l v u hist res s) : Serial ctx child u hist.events s := by
  cases h with
  | exit path =>
    simpa only [SecondCopy.History.events,List.append_nil] using shift a path
  | step prior run _ =>
    have f := shift a prior
    exact join f (duplicate a.toWorking f.next run)

theorem denominator {hist res} (a : PipelineAccess ctx child l v u)
    (h : CosetPhase.Reach ctx.place l v u hist res s) : Serial ctx child u hist.events s := by
  cases h with
  | exit path =>
    simpa only [CosetPhase.History.events,List.append_nil] using copy a path
  | step prior j run _ =>
    have f := copy a prior
    exact join f (twist (a.turns _) (a.denominator prior j) f.next run)

theorem reciprocal {hist res} (a : PipelineAccess ctx child l v u)
    (h : Inverting.Reach ctx.place l v u hist res s) : Serial ctx child u hist.events s := by
  cases h with
  | exit path =>
    simpa only [Inverting.History.events,List.append_nil] using denominator a path
  | step prior j run _ =>
    have f := denominator a prior
    exact join f (invert a.inverse (a.divisor prior j) f.next run)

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
    exact join f (twist (a.turns _) (a.restore prior j) f.next run)

#print axioms twist
#print axioms shift
#print axioms copy
#print axioms denominator
#print axioms reciprocal
#print axioms division
#print axioms restore
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Native
