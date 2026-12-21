import Proofs.KzgVerifyCellKzgProofBatch.ARMIntegrateChild
import Proofs.KzgVerifyCellKzgProofBatch.ARMInterpolationSerial
import Proofs.KzgVerifyCellKzgProofBatch.ARMExpansionFlow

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

inductive Interpolating (ctx : Context) (env : BorrowEnvironment ctx.parent (fun _ => True)) :
    Nat → Machine → Log → Machine → Prop where
  | interpolate {i x e y} (run : FramedSchedule
      (Crypto.Kzg.Interpolate.ARM64.imageAt (Integrate.target ctx.place))
      env modelStep (modelEnvironment env) i x e y) : Interpolating ctx env i x e y

theorem interpolation {r : Integrate.Request ctx.place s} (accept : Contains child (Interpolating ctx))
    (g : Rights ctx (Integrate.entered ctx.place s)) (h : Integrate.Run r e t) :
    Flow ctx child (Integrate.entered ctx.place s) e t := by
  have exec := Crypto.Kzg.Interpolate.ARM64.serialInterpolation h.native
  rw [r.cpu] at exec
  exact .linked g (.abi h.returned.abi) exec (fun env {_ _ _} way => .call (accept env (.interpolate way)))

#print axioms interpolation
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Native
