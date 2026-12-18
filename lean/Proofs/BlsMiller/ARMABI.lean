import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Basic
import Proofs.BlsMiller.ARMReturn
import Proofs.AES128CTR.ARM64Registers
import Proofs.ARM64.ImportedScheduledGuarantees

set_option autoImplicit false
namespace Crypto.BlsMiller.ARM64

open Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (RegisterFrame)
open Arm64 (State)

theorem Returned.abi {s u t : State} (facts : Returned s u t)
    (kept : RegisterFrame (fun i => i == 18) s t) : ModeledCPUABI s t := by
  refine ⟨?_, facts.stack, kept.vectors, kept.fpsr, kept.threadPointer⟩
  funext i
  change t.readReg64 (.gpr (BitVec.ofNat 5 (18 + i.val))) =
    s.readReg64 (.gpr (BitVec.ofNat 5 (18 + i.val)))
  fin_cases i <;> first
    | exact facts.saved 0
    | exact facts.saved 1
    | exact facts.saved 2
    | exact facts.saved 3
    | exact facts.saved 4
    | exact facts.saved 5
    | exact facts.saved 6
    | exact facts.saved 7
    | exact facts.saved 8
    | exact facts.saved 9
    | exact facts.saved 10
    | exact facts.saved 11
    | apply kept.regs; decide

#print axioms Returned.abi

end Crypto.BlsMiller.ARM64
