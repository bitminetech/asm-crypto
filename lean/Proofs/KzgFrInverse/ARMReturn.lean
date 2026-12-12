import Proofs.KzgFrInverse.ARMOne
import Proofs.KzgFrInverse.ARMRestoration

namespace Crypto.Kzg.FrInverse.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (restoreCode restoreState return_code restored_register savedRegister)
open Crypto.Poly1305.ARM64 (run_append)

def resultCursors : List Instr :=
  [.addSubImm .W64 .ADD .x11 .sp 0 false, .addSubImm .W64 .ADD .x12 .x19 0 false]

def resultPointers (s : State) : State :=
  ((s.writeReg64 .x11 s.sp).writeReg64 .x12 (s.readReg64 .x19)).setPC (s.pc + 8#64)

theorem result_cursors_effect (s : State) : runDecoded resultCursors s = resultPointers s := by
  simp (config := {decide := true}) [resultCursors, resultPointers, runDecoded, execInstWithSvc,
    execAddSubImm, evalAddSub, addWithCarry64_add, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setPC, State.advancePC, RegFile.read, RegFile.write,
    Reg.x11, Reg.x12, Reg.x19, BitVec.add_assoc]

def releaseLocals : List Instr := [.addSubImm .W64 .ADD .sp .sp 64 false]

def released (s : State) : State := (s.writeReg64 .sp (s.sp + 64#64)).setPC (s.pc + 4#64)

theorem release_effect (s : State) : runDecoded releaseLocals s = released s := by
  simp [releaseLocals, released, runDecoded, execInstWithSvc, execAddSubImm, evalAddSub,
    addWithCarry64_add, State.readReg, State.writeReg, State.writeReg64, State.setPC, State.advancePC]

theorem power_return_split :
    powerReturn = resultCursors ++ (copyPair ++ copyPair) ++ releaseLocals ++ restoreCode 96 := rfl

end Crypto.Kzg.FrInverse.ARM64
