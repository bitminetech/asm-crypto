import Proofs.BlsFpMul.ARMStandardBody
import Proofs.BlsFpMul.ARMStack

namespace Crypto.BlsFpMul.ARM64

open Arm64 Crypto.ARM64.Imported

def stagedPrepared (s : State) : State := runDecoded stagedMoves (entered s)

theorem staged_prepared_facts (s : State) :
    (stagedPrepared s).readReg64 .x0 = s.readReg64 .x2 ∧
    (stagedPrepared s).readReg64 .x1 = s.readReg64 .x0 ∧
    (stagedPrepared s).readReg64 .x2 = s.readReg64 .x1 ∧
    (stagedPrepared s).readReg64 .lr = s.readReg64 .lr ∧
    (stagedPrepared s).mem = frameMemory s ∧
    (stagedPrepared s).sp = s.sp - 32#64 ∧
    (stagedPrepared s).pc = s.pc + 28#64 ∧
    (stagedPrepared s).status = s.status := by
  simp (config := {decide := true}) [stagedPrepared, staged_moves_effect, entered,
    State.readReg64, State.setPC, State.setMem, State.writeReg64, RegFile.read, RegFile.write,
    Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.lr, BitVec.add_assoc]

end Crypto.BlsFpMul.ARM64
