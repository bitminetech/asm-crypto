import Proofs.KzgRecoverCellsAndKzgProofs.ARMScatterFlow
import Proofs.KzgVerifyCellKzgProofBatch.ARMPowerFlow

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

open Crypto.Kzg.FrMul.ARM64 (Invocation)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment)

inductive Multiplying (ctx : Context) (env : BorrowEnvironment ctx.parent (fun _ => True)) :
    Nat → Machine → Log → Machine → Prop where
  | mul {i x e y}
      (run : FramedSchedule (fun _ : Unit => Crypto.Kzg.FrMul.ARM64.program (FactorCall.target ctx.place .mul))
        env modelStep (modelEnvironment env) i x e y) : Multiplying ctx env i x e y

theorem multiply {e : Log} {c : Invocation (FactorCall.target ctx.place .mul)}
    (accept : Contains child (Multiplying ctx)) (g : Rights ctx c.cpu)
    (run : Multiply.Run c e) :
    Flow ctx child c.cpu e (Multiply.out c.cpu) := by
  have path := Crypto.ARM64.Linked.replay_linked
    (imageAt := fun _ : Unit => Crypto.Kzg.FrMul.ARM64.program (FactorCall.target ctx.place .mul)) (routine := ()) run.path
    (Crypto.Poly1305.ARM64.checkStraightLine_permitted Crypto.Kzg.FrMul.ARM64.verified_code.2)
  have fixed : Crypto.AES128CTR.ARM64.RegisterFrame Crypto.AES128CTR.ARM64.nativeSaved
      c.cpu (Multiply.out c.cpu) :=
    Crypto.AES128CTR.ARM64.decoded_register_frame _ Crypto.Kzg.FrMul.ARM64.code c.cpu (by decide +kernel)
  exact .linked g (.frame fixed (by decide)) path (fun env {_ _ _} way => .call (accept env (.mul way)))


theorem factorMul {zero} {j : FactorCall.Product.Site zero ctx.place s}
    (accept : Contains child (Multiplying ctx)) (g : Rights ctx s) (run : FactorCall.Product.Ran j xs log t) :
    Serial ctx child s (xs ++ log) t := by
  have before := wrap (child := child) g run.path
  rw [← j.machine] at before
  rw [run.output]
  cases zero <;> exact join before (multiply accept before.next run.body)

theorem pointMul {p} {j : Products.Site p ctx.place s}
    (accept : Contains child (Multiplying ctx)) (g : Rights ctx s) (run : Products.Ran j xs log t) :
    Serial ctx child s (xs ++ log) t := by
  have before := wrap (child := child) g run.path
  rw [← j.machine] at before
  rw [run.output]
  cases p <;> exact join before (multiply accept before.next run.body)

#print axioms multiply
#print axioms factorMul
#print axioms pointMul
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Native
