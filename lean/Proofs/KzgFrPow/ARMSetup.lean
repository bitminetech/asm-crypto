import Proofs.KzgFrPow.ARMCode
import Proofs.KzgFrInverse.ARMWordCopy

namespace Crypto.Kzg.FrPow.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (enteredState enter_code frameMem saveCode)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.X25519.Mul.ARM64 (mov)

open Crypto.Kzg.FrInverse.ARM64 (copyPair)

structure SaveGrants (s : State) : Prop where
  aligned : s.spAligned = true
  saveAligned : (s.sp - 96#64) &&& 15#64 = 0#64
  writes : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true

def powerLocals (s : State) : Word := s.sp - 192#64

def setup : List Instr := saveCode 96 ++ [
  .addSubImm .W64 .SUB .sp .sp 96 false, mov .x19 .x2, mov .x20 .x1,
  .addSubImm .W64 .ADD .x11 .x0 0 false, .addSubImm .W64 .ADD .x12 .sp 32 false]

def setupState (s : State) : State :=
  let saved := enteredState s 96
  let assigned := (((saved.writeReg64 .sp (powerLocals s)).writeReg64 .x19 (s.readReg64 .x2)).writeReg64
    .x20 (s.readReg64 .x1)).writeReg64 .x11 (s.readReg64 .x0)
  (assigned.writeReg64 .x12 (powerLocals s + 32#64)).setPC (s.pc + 48#64)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem setup_effect (s : State) (can : SaveGrants s) : runDecoded setup s = setupState s := by
  have prologue : runDecoded (saveCode 96#64) s = enteredState s 96#64 :=
    enter_code s _ can.aligned can.saveAligned can.writes
  rw [setup, run_append]
  change runDecoded _ (runDecoded (saveCode 96#64) s) = _
  rw [prologue]
  have adjust : (AddWithCarry64 (s.sp - 96#64) (18446744073709551519#64) true).1 = powerLocals s := by
    change (AddWithCarry64 (s.sp - 96#64) (~~~96#64) true).1 = _
    rw [addWithCarry64_sub, BitVec.sub_sub]
    rfl
  simp (config := {decide := true}) [runDecoded, setupState, mov, enteredState, execInstWithSvc,
    execAddSubImm, evalAddSub, execLogicalShift, evalLogical, shiftVal, shift64, State.setPC, State.advancePC, State.setMem,
    State.writeReg, State.writeReg64, State.readReg, State.readReg64, RegFile.read, RegFile.write,
    Reg.x0, Reg.x1, Reg.x2, Reg.x11, Reg.x12, Reg.x19, Reg.x20, Reg.x29, Reg.xzr,
    addWithCarry64_add, BitVec.add_assoc, adjust]

theorem setup_state (s : State) :
    (setupState s).pc = s.pc + 48#64 ∧ (setupState s).sp = powerLocals s ∧
      (setupState s).status = s.status ∧ (setupState s).mem = frameMem s 96 ∧
      (setupState s).readReg64 .x11 = s.readReg64 .x0 ∧
      (setupState s).readReg64 .x12 = powerLocals s + 32#64 ∧
      (setupState s).readReg64 .x19 = s.readReg64 .x2 ∧
      (setupState s).readReg64 .x20 = s.readReg64 .x1 := by
  simp (config := {decide := true}) [setupState, enteredState, State.writeReg64, State.readReg64,
    State.setPC, State.setMem, RegFile.read, RegFile.write, Reg.x11, Reg.x12, Reg.x19, Reg.x20, Reg.x29]

theorem power_entry_split : initializeCode = setup ++ (copyPair ++ copyPair) ++ setOne ++
    [Crypto.X25519.Mul.ARM64.movz .x21 255] := rfl

end Crypto.Kzg.FrPow.ARM64
