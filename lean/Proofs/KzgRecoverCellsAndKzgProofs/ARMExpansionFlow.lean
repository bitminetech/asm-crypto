import Proofs.KzgRecoverCellsAndKzgProofs.ARMValidationFlow
import Proofs.KzgVerifyCellKzgProofBatch.ARMExpansionFlow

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

open Crypto.Kzg.RootsOfUnity.Qualified.ARM64 (imageAt path_preserves_platform)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment)
open Crypto.Kzg.VerifyImpl.ARM64.Stages (Fixed)
open Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Native (reversalFixed)
inductive Expanding (ctx : Context) (env : BorrowEnvironment ctx.parent (fun _ => True)) :
    Nat → Machine → Log → Machine → Prop where
  | roots (p : Transform.Phase) {i x e y} (run : FramedSchedule (imageAt (Transform.target ctx.place p.step))
      env modelStep (modelEnvironment env) i x e y) : Expanding ctx env i x e y
  | reverse {i x e y} (run : FramedSchedule
      (fun _ : Unit => Crypto.KzgBitReversal.ARM64.image (Transform.target ctx.place .reverse))
      env modelStep (modelEnvironment env) i x e y) : Expanding ctx env i x e y

theorem roots {p : Transform.Phase} {first : Transform.First p ctx.place s}
    (accept : Contains child (Expanding ctx)) (g : Rights ctx s)
    (roots : Transform.Natural first xs log t) : Serial ctx child s (xs ++ log) t := by
  have one := wrap (child := child) g roots.path
  exact join one (.linked one.next (.frame (path_preserves_platform roots.body.path) (by decide))
    roots.body.path (fun env {_ _ _} way => .call (accept env (.roots p way))))

theorem reverse {second : Transform.Second ctx.place s}
    (accept : Contains child (Expanding ctx)) (g : Rights ctx s)
    (reverse : Transform.Reversal second xs log t) : Serial ctx child s (xs ++ log) t := by
  have three := wrap (child := child) g reverse.path
  have path := reverse.body.path
  unfold Transform.ReversePath at path
  rw [second.machine] at path
  exact join three (.linked three.next (reversalFixed path) path
    (fun env {_ _ _} way => .call (accept env (.reverse way))))

#print axioms roots
#print axioms reverse
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Native
