import Proofs.KzgRecoverCellsAndKzgProofs.ARMPointFlow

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

inductive FftCall (ctx : Context) (env : BorrowEnvironment ctx.parent (fun _ => True)) :
    Nat → Machine → Log → Machine → Prop where
  | run (b : Transforms.Step) {i x e y} (path : FramedSchedule (Crypto.Kzg.Fft.ARM64.imageAt (Spectral.target ctx.place b))
      env modelStep (modelEnvironment env) i x e y) :
      FftCall ctx env i x e y

theorem fft {b} {j : Spectral.Plain b ctx.place s}
    (accept : Contains child (FftCall ctx)) (g : Rights ctx s)
    (h : Spectral.Pass j xs log t) : Serial ctx child s (xs ++ log) t := by
  have first := wrap (child := child) g h.setup
  rw [← j.machine] at first
  have p := h.execution.path
  exact join first (.linked first.next (.frame (Crypto.Kzg.Fft.ARM64.path_platform p) (by decide)) p
    (fun env {_ _ _} path => .call (accept env (.run b path))))

inductive BatchInverseCall (ctx : Context) (env : BorrowEnvironment ctx.parent (fun _ => True)) :
    Nat → Machine → Log → Machine → Prop where
  | run {i x e y} (path : FramedSchedule (Crypto.Kzg.BatchInverse.ARM64.imageAt (Inverting.target ctx.place))
      env modelStep (modelEnvironment env) i x e y) :
      BatchInverseCall ctx env i x e y

theorem invert {j : Inverting.Invoke ctx.place s}
    (accept : Contains child (BatchInverseCall ctx)) (g : Rights ctx s)
    (h : Inverting.Pass j xs log t) : Serial ctx child s (xs ++ log) t := by
  have first := wrap (child := child) g h.setup
  rw [← j.machine] at first
  have p := h.execution.path
  exact join first (.linked first.next (.frame (Crypto.Kzg.BatchInverse.ARM64.path_platform p) (by decide)) p
    (fun env {_ _ _} path => .call (accept env (.run path))))

#print axioms fft
#print axioms invert
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Native
