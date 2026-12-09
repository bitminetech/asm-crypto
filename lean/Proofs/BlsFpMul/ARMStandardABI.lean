import Proofs.BlsFpMul.ARMStandardSerial
import Proofs.BlsFpMul.ARMAuthority

namespace Crypto.BlsFpMul.ARM64

open Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (RegisterFrame)

def stagedRun (s : Arm64.State) := runDecoded stagedCode s

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8500000 in
theorem staged_untouched (s : Arm64.State) : RegisterFrame untouchedSaved s (stagedRun s) := by
  apply Crypto.AES128CTR.ARM64.decoded_register_frame
  decide +kernel

set_option maxRecDepth 22000 in
theorem staged_untouched_or_saved (s : Arm64.State) (r : Fin 13)
    (r19 : (stagedRun s).readReg64 .x19 = s.readReg64 .x19)
    (r20 : (stagedRun s).readReg64 .x20 = s.readReg64 .x20)
    (r21 : (stagedRun s).readReg64 .x21 = s.readReg64 .x21)
    (r22 : (stagedRun s).readReg64 .x22 = s.readReg64 .x22) :
    nonvolatile (stagedRun s) r = nonvolatile s r := by
  obtain ⟨i, bound⟩ := r
  interval_cases i
  all_goals first | exact r19 | exact r20 | exact r21 | exact r22 |
    exact (staged_untouched s).regs _ (by simp only [Fin.val_mk]; decide)

theorem staged_abi (s : Arm64.State) (o : StagedOperands s) :
    ModeledCPUABI s (stagedRun s) := by
  obtain ⟨_, _, _, _, stack, _, _, r19, r20, r21, r22⟩ := staged_serial s o
  have held := staged_untouched s
  have callee : nonvolatile (stagedRun s) = nonvolatile s := by
    funext r
    exact staged_untouched_or_saved s r r19 r20 r21 r22
  exact ⟨callee, stack, held.vectors, held.fpsr, held.threadPointer⟩

end Crypto.BlsFpMul.ARM64
