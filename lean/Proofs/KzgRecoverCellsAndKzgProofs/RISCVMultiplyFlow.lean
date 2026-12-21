import Proofs.KzgRecoverCellsAndKzgProofs.RISCVScatterFlow
import Proofs.KzgVerifyCellKzgProofBatch.RISCVPowerFlow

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

open Crypto.Kzg.FrMul.RISCV64 (Invocation)
open Crypto.BlsG2Uncompress.RISCV64 (Walk TextImage)
local notation "StagesRun" => Crypto.Kzg.VerifyImpl.RISCV64.Stages.Scheduled

inductive Multiplying (ctx : Context) (env : Ambient ctx.parent) :
    Nat → Machine → CPU → Log → Machine → CPU → Prop where
  | mul {i m x e n y} (c : Invocation (FactorCall.target ctx.place .mul))
      (serial : Multiply.Run c e) (run : StagesRun env i m x (nativeEvents e) n y) :
      Multiplying ctx env i m x (nativeEvents e) n y

theorem multiply {ops : Transform.Log} {c : Invocation (FactorCall.target ctx.place .mul)}
    (accept : Contains child (Multiplying ctx)) (g : Rights ctx c.cpu)
    (run : Multiply.Run c ops) :
    Flow ctx child c.cpu (nativeEvents ops) (Multiply.out c.cpu) := by
  have image : TextImage Crypto.Kzg.FrMul.riscvInstructions (FactorCall.target ctx.place .mul) c.cpu :=
    ⟨c.code,c.executable⟩
  have path := Walk.poly image (Crypto.Kzg.Challenge.RISCV64.Code.verified .linuxProbe .multiply) run.path
  have h := Crypto.Kzg.FrMul.RISCV64.result_from_agreement c run.path
    (Crypto.RISCV64.BorrowAgreement.refl _ _)
  exact .walk g ⟨h.saved 3 (by decide),h.saved 4 (by decide)⟩ path (fun env {_ _ _ _ _} way => accept env (.mul c run way))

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
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Native
