import Proofs.BlsG1Uncompress.ARMScheduled
import Proofs.BlsFp12Mul.ARMView

namespace Crypto.BlsG1Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline (BorrowScope)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)
open Crypto.BlsFp12Mul.ARM64 (view view_reg)
open Crypto.Poly1305.ARM64 (call_state)

theorem platform_of_abi {s t : State} (abi : Crypto.ARM64.Imported.ModeledCPUABI s t) : Platform s t := by
  refine ⟨?_, abi.vectors, abi.fpsr, abi.threadPointer⟩
  intro i kept
  have idx : i = 18#5 := BitVec.eq_of_toNat_eq (beq_iff_eq.mp kept)
  subst i
  exact congrFun abi.nonvolatile (0 : Fin 13)

theorem platform_of_view {s t : State} (scope : BorrowScope)
    (frame : Platform (view scope s) (view scope t)) : Platform s t := by
  refine ⟨?_, frame.vectors, frame.fpsr, frame.threadPointer⟩
  intro i kept
  simpa only [view_reg] using frame.regs i kept

theorem invoke_platform (site : CallSite) (s : State) : Platform s (entered site s) := by
  let args := runDecoded site.arguments s
  have prepare : Platform s args := decoded_register_frame _ _ _ (by cases site <;> decide +kernel)
  have enter : Platform args (entered site s) := by
    unfold entered CallSite.branch
    rw [call_state]
    refine ⟨?_, rfl, rfl, rfl⟩
    intro i kept
    have idx : i = 18#5 := BitVec.eq_of_toNat_eq (beq_iff_eq.mp kept)
    subst i
    exact Crypto.BlsFpCanonical.ARM64.branch_reg _ _ _ _ (by decide)
  exact prepare.trans enter

theorem head_platform (s : State) : Platform s (headState s) := by
  exact decoded_register_frame _ _ _ (by decide +kernel)

end Crypto.BlsG1Uncompress.ARM64
