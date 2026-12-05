import Proofs.BlsFp2Mul.ARMFrame
import Proofs.BlsFp2Mul.ARMTrace
import Proofs.ARM64.ImportedABI

namespace Crypto.BlsFp2Mul.ARM64

open Crypto.ARM64.Imported (runDecoded trace_read_write_reg64 nonvolatile)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)
open Crypto.Poly1305 (Word)

def untouchedMask (r : Nat) : Bool := decide (r = 18 ∨ r = 29 ∨ r = 30)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 9000000 in
theorem untouched (s : Arm64.State) : RegisterFrame untouchedMask s (runDecoded code s) := by
  apply decoded_register_frame
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 9000000 in
theorem restored_control (s : Arm64.State) :
    (restored s).pc = s.readReg64 .lr ∧ (restored s).sp = s.sp + 384#64 ∧
      (restored s).status = s.status ∧ (restored s).mem = s.mem := by
  simp [restored, Arm64.State.setPC, Arm64.State.writeReg64, Arm64.RegFile.write]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 11000000 in
theorem restored_register (s : Arm64.State) (i : Nat) (within : i < 10) :
    (restored s).readReg64 (.gpr (BitVec.ofNat 5 (19+i))) =
      s.mem.read64 (s.sp + BitVec.ofNat 64 (288+8*i)) := by
  interval_cases i <;>
    simp (config := {decide := true}) [restored, trace_read_write_reg64, Arm64.State.setPC,
      Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.RegFile.read, Arm64.RegFile.write]

theorem saved_abi (s out : Arm64.State) (held : RegisterFrame untouchedMask s out)
    (saved : ∀ i : Nat, i < 10 → out.readReg64 (.gpr (BitVec.ofNat 5 (19+i))) = savedValue s i)
    (stack : out.sp = s.sp) : Crypto.ARM64.Imported.ModeledCPUABI s out := by
  refine ⟨?_, stack, held.vectors, held.fpsr, held.threadPointer⟩
  funext r
  obtain ⟨j, hj⟩ := r
  interval_cases j
  · exact held.regs 18 (by decide)
  · exact saved 0 (by decide)
  · exact saved 1 (by decide)
  · exact saved 2 (by decide)
  · exact saved 3 (by decide)
  · exact saved 4 (by decide)
  · exact saved 5 (by decide)
  · exact saved 6 (by decide)
  · exact saved 7 (by decide)
  · exact saved 8 (by decide)
  · exact saved 9 (by decide)
  · exact held.regs 29 (by decide)
  · exact held.regs 30 (by decide)

end Crypto.BlsFp2Mul.ARM64
