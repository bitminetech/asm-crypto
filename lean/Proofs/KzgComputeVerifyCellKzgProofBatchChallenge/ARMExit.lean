import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMFragments
import Proofs.KzgComputeChallenge.ARMFinish

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 26000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Kzg.ComputeChallenge.ARM64 (FinishReady)
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)
open Crypto.HMACSHA256.ARM64 (restoreCode restoreState return_code savedRegister)

theorem finish_code : finish = restoreCode 96#64 := by
  rw [finish_bytes]
  rfl

theorem finish_effect {s u : State} (h : FinishReady s u) :
    let v := runDecoded finish u
    v.pc = s.readReg64 .lr ∧ v.sp = s.sp ∧ v.mem = u.mem ∧
    v.status = u.status ∧ v.readReg64 .x0 = u.readReg64 .x0 ∧ FixedCPU u v ∧
    ∀ i : Fin 12, v.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val) := by
  rw [finish_code,return_code u _ h.aligned h.readable]
  exact h.chart

#print axioms finish_effect
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
