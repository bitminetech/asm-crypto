import Proofs.KzgRecoverCellsAndKzgProofs.RISCVFourierFlow

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Native
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Entrance
open EthLib.Cryptography.Kzg (CosetEvals)
open Crypto.Baseline (Address Region)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Log)
open Crypto.RISCV64.SailPort
open Crypto.BlsClearCofactor.RISCV64 (Ambient)
variable {ctx : Context} {child : Extension ctx} {s t u w z : CPU} {l : Layout} {v : Input}
  {ys : List CosetEvals} {xs log tr es fs : Transform.Log}

structure Arithmetic (ctx : Context) (child : Extension ctx) (l : Layout) (v : Input) (u : CPU) : Prop
    extends Working ctx child v u where
  transform : Contains child (FftCall ctx)
  inverse : Contains child (BatchInverseCall ctx)

theorem spectral {hist res} (a : Arithmetic ctx child l v u)
    (h : Spectral.Reach ctx.place l v u hist res s) : Serial ctx child u hist.events s := by
  cases h with
  | exit path => simpa only [Spectral.History.events,List.append_nil] using forward a.toWorking path
  | forward prior j run _ =>
    have f := forward a.toWorking prior
    exact join f (fft a.transform f.next run)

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
    exact join f (fft a.transform f.next run)

#print axioms spectral
#print axioms times
#print axioms numerator
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Native
