import Proofs.KzgRecoverCellsAndKzgProofs.ARMMultiplyFlow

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

inductive Field (ctx : Context) (env : BorrowEnvironment ctx.parent (fun _ => True)) :
    Nat → Machine → Log → Machine → Prop where
  | sub {i x e y} (run : FramedSchedule (fun _ : Unit => Crypto.Kzg.FrSub.ARM64.program (FactorCall.target ctx.place .sub))
      env modelStep (modelEnvironment env) i x e y) : Field ctx env i x e y
  | neg {i x e y} (run : FramedSchedule (fun _ : Unit => Crypto.KzgFrNeg.ARM64.image (FactorCall.target ctx.place .neg))
      env modelStep (modelEnvironment env) i x e y) : Field ctx env i x e y

theorem sub {j : FactorCall.Minus.Site ctx.place s}
    (accept : Contains child (Field ctx))
    (g : Rights ctx s) (h : FactorCall.Minus.Ran j xs log t) : Serial ctx child s (xs ++ log) t := by
  have before := wrap (child := child) g h.path
  rw [← j.machine] at before
  rw [h.output]
  have path := Crypto.ARM64.Linked.replay_linked
    (imageAt := fun _ : Unit => Crypto.Kzg.FrSub.ARM64.program (FactorCall.target ctx.place .sub))
    (routine := ()) h.body.path
    (Crypto.Poly1305.ARM64.checkStraightLine_permitted Crypto.Kzg.FrSub.ARM64.verified_code.2)
  have fixed := Crypto.Kzg.FrSub.ARM64.Quotient.serial_registers j.call.cpu
  exact join before (.linked before.next (.frame fixed (by decide)) path
    (fun env {_ _ _} way => .call (accept env (.sub way))))

theorem neg {j : FactorCall.Constant.Site ctx.place s}
    (accept : Contains child (Field ctx))
    (g : Rights ctx s) (h : FactorCall.Constant.Ran j xs log t) : Serial ctx child s (xs ++ log) t := by
  have before := wrap (child := child) g h.path
  rw [← j.machine] at before
  rw [h.output]
  have path := Crypto.ARM64.Linked.replay_linked
    (imageAt := fun _ : Unit => Crypto.KzgFrNeg.ARM64.image (FactorCall.target ctx.place .neg))
    (routine := ()) h.body.path
    (Crypto.Poly1305.ARM64.checkStraightLine_permitted Crypto.KzgFrNeg.ARM64.image_decodes)
  have fixed := (Crypto.Kzg.VerifyImpl.ARM64.Neg.completed j.call).2.2.2.2
  exact join before (.linked before.next (.frame fixed (by decide)) path
    (fun env {_ _ _} way => .call (accept env (.neg way))))

#print axioms sub
#print axioms neg
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Native
