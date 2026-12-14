import Proofs.ARM64.ImportedABI
import Proofs.BlsFp6Mul.ARMAddSub

namespace Crypto.BlsFp6Mul.ARM64

open Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (RegisterFrame)

theorem ModeledCPUABI.register_frame {s t : Arm64.State} (h : ModeledCPUABI s t) :
    RegisterFrame keepPlatform s t := by
  refine ⟨?_, h.vectors, h.fpsr, h.threadPointer⟩
  intro r held
  have bound : 18 ≤ r.toNat ∧ r.toNat ≤ 29 := of_decide_eq_true held
  let i : Fin 13 := ⟨r.toNat - 18, by omega⟩
  have eq : BitVec.ofNat 5 (18 + i.val) = r := by
    apply BitVec.eq_of_toNat_eq
    rw [show 18+i.val = r.toNat by change 18+(r.toNat-18) = r.toNat; omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt r.isLt]
  have saved := congrFun h.nonvolatile i
  change t.readReg64 (.gpr (BitVec.ofNat 5 (18+i.val))) =
    s.readReg64 (.gpr (BitVec.ofNat 5 (18+i.val))) at saved
  simpa only [eq] using saved

end Crypto.BlsFp6Mul.ARM64
