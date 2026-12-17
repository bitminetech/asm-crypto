import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMCapacity

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported

private theorem branch_status (s : State) (delta : BitVec 64) :
    runDecoded [.cbz .W64 true .x0 delta] s =
      s.setPC (s.pc + if s.readReg64 .x0 = 0 then 4#64 else delta) := by
  by_cases zero : s.readReg64 .x0 = 0
  · change s.regs.read 0#5 = 0#64 at zero
    simp [runDecoded,execInstWithSvc, State.advancePC, State.setPC, zero, State.readReg,State.readReg64]
  · change s.regs.read 0#5 ≠ 0#64 at zero
    simp [runDecoded,execInstWithSvc, zero, State.readReg,State.readReg64]

theorem commitBad_effect (s : State) :
    runDecoded commitBad s = s.setPC (s.pc + if s.readReg64 .x0 = 0 then 4#64 else 304#64) := by
  rw [commitBad_bytes]
  exact branch_status s 304

theorem indicesBad_effect (s : State) :
    runDecoded indicesBad s = s.setPC (s.pc + if s.readReg64 .x0 = 0 then 4#64 else 156#64) := by
  rw [indicesBad_bytes]
  exact branch_status s 156

theorem proofBad_effect (s : State) :
    runDecoded proofBad s = s.setPC (s.pc + if s.readReg64 .x0 = 0 then 4#64 else 280#64) := by
  rw [proofBad_bytes]
  exact branch_status s 280

theorem cellBad_effect (s : State) :
    runDecoded cellBad s = s.setPC (s.pc + if s.readReg64 .x0 = 0 then 4#64 else 84#64) := by
  rw [cellBad_bytes]
  exact branch_status s 84

theorem hashBad_effect (s : State) :
    runDecoded hashBad s = s.setPC (s.pc + if s.readReg64 .x0 = 0 then 4#64 else 20#64) := by
  rw [hashBad_bytes]
  exact branch_status s 20

#print axioms commitBad_effect
#print axioms indicesBad_effect
#print axioms proofBad_effect
#print axioms cellBad_effect
#print axioms hashBad_effect
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
