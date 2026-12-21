import Proofs.KzgRecoverCellsAndKzgProofs.RISCVMultiplyFlow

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
open Crypto.BlsG2Uncompress.RISCV64 (Walk TextImage)

theorem sub {j : FactorCall.Minus.Site ctx.place s}
    (accept : Contains child (Decoder ctx))
    (g : Rights ctx s) (h : FactorCall.Minus.Ran j xs log t) : Serial ctx child s (xs ++ log) t := by
  have before := wrap (child := child) g h.path
  rw [← j.machine] at before
  rw [h.output]
  have path := Walk.scalar ⟨j.call.code,j.call.executable⟩
    Crypto.Kzg.FrSub.RISCV64.sail_image h.body.path
  have kept := Crypto.Kzg.FrSub.RISCV64.Quotient.preserves_registers j.call.cpu
  exact join before (.walk before.next ⟨kept 3 (by decide),kept 4 (by decide)⟩ path
    (fun env {_ _ _ _ _} way => accept env (.native way)))

theorem neg {j : FactorCall.Constant.Site ctx.place s}
    (accept : Contains child (Decoder ctx))
    (g : Rights ctx s) (h : FactorCall.Constant.Ran j xs log t) : Serial ctx child s (xs ++ log) t := by
  have before := wrap (child := child) g h.path
  rw [← j.machine] at before
  rw [h.output]
  have path := Walk.poly ⟨j.call.code,j.call.executable⟩
    Crypto.Kzg.VerifyImpl.RISCV64.Stages.negate_image h.body.path
  have kept := (Crypto.Kzg.VerifyImpl.RISCV64.Neg.completed j.call).2.2
  exact join before (.walk before.next ⟨kept 3 (by decide),kept 4 (by decide)⟩ path
    (fun env {_ _ _ _ _} way => accept env (.native way)))

#print axioms sub
#print axioms neg
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Native
