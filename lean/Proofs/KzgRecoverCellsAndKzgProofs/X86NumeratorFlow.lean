import Proofs.KzgRecoverCellsAndKzgProofs.X86FourierFlow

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

structure Arithmetic (ctx : Context) (child : Extension ctx) (l : Layout) (v : Input) (u : Cpu) : Prop
    extends Working ctx child v u where
  transform : Contains child (FftCall ctx)
  inverse : Contains child (BatchInverseCall ctx)
  initial : ∀ {s hist ys}, Duplicate.Reach ctx.place l v u hist (some ys) s →
    ∀ j : Spectral.Plain .forward ctx.place s, FftRights (ctx := ctx) j
  back : ∀ {s hist ys}, PointLoop.Reach ctx.place l v u hist (some ys) s →
    ∀ j : Spectral.Plain .numerator ctx.place s, FftRights (ctx := ctx) j
  divisor : ∀ {s hist ys}, CosetPhase.Reach ctx.place l v u hist (some ys) s →
    ∀ j : Inverting.Invoke ctx.place s, BatchInverseRights (ctx := ctx) j

theorem spectral {hist res} (a : Arithmetic ctx child l v u)
    (h : Spectral.Reach ctx.place l v u hist res s) : Serial ctx child u hist.events s := by
  cases h with
  | exit path => simpa only [Spectral.History.events,List.append_nil] using forward a.toWorking path
  | forward prior j run _ =>
    have f := forward a.toWorking prior
    exact join f (fft a.transform (a.initial prior j) f.next run)

theorem times {hist res} (a : Arithmetic ctx child l v u)
    (h : PointLoop.Reach ctx.place l v u hist res s) : Serial ctx child u hist.events s := by
  cases h with
  | exit path =>
    simpa only [PointLoop.History.events,PointLoop.logs,List.flatMap_nil,List.append_nil] using spectral a path
  | forward prior run _ =>
    have f := spectral a prior
    exact join f (pointwise a.toWorking f.next run)

theorem numerator {hist res} (a : Arithmetic ctx child l v u)
    (h : Numerator.Reach ctx.place l v u hist res s) : Serial ctx child u hist.events s := by
  cases h with
  | exit path => simpa only [Numerator.History.events,List.append_nil] using times a path
  | numerator prior j run _ =>
    have f := times a prior
    exact join f (fft a.transform (a.back prior j) f.next run)

#print axioms spectral
#print axioms times
#print axioms numerator
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Native
