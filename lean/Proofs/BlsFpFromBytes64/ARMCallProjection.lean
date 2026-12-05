import Proofs.BlsFpFromBytes64.ARMDispatch

namespace Crypto.BlsFpFromBytes64.ARM64

open Arm64
open Crypto.Poly1305.ARM64 (call_state)

theorem entered_keeps_reg (i : Stage) (s : State) (r : BitVec 5) (other : r ≠ 30#5) :
    (entered i s).readReg64 (.gpr r) = (stateArgs i s).readReg64 (.gpr r) := by
  let t := stateArgs i s
  change (Crypto.ChaCha20.ARM64.execute i.branch t).readReg64 (.gpr r) = t.readReg64 (.gpr r)
  rw [Stage.branch, call_state]
  simp only [State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write, beq_iff_eq,
    if_neg (by decide : 30#5 ≠ 31#5), if_neg other]

end Crypto.BlsFpFromBytes64.ARM64
