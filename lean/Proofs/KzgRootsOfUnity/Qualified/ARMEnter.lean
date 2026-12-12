import Proofs.KzgRootsOfUnity.Qualified.ARMCode
import Proofs.KzgFrFromU64.ARMEntry
import Proofs.KzgFrPow.ARMSetup

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.Kzg.RootsOfUnity.Qualified.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_sub)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (enteredState enter_code saveCode frameMem writeWords_canRead)
open Crypto.Kzg.FrPow.ARM64 (SaveGrants)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.X25519.Mul.ARM64 (mov)

def locals (s : State) : Word := s.sp - 176#64

def orderWord (s : State) : Word := s.mem.read64 (s.readReg64 .x0)

def entered (s : State) : State :=
  let saved := enteredState s 96
  let assigned := ((saved.writeReg64 .sp (locals s)).writeReg64 .x19 (s.readReg64 .x1))
  (assigned.writeReg64 .x20 (orderWord s)).setPC (s.pc + 40#64)

private theorem load_order (s : State) (read : s.mem.canRead (s.readReg64 .x0) 8 = true) :
    execute (.ldr .W64 .X64 false .x20 (.Offset .x0 0)) s =
      (s.writeReg64 .x20 (orderWord s)).advancePC := by
  have grant : s.mem.canRead (s.regs.read 0#5) 8 = true := read
  simp [execute, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, State.readReg, State.writeReg, State.readReg64,
    State.writeReg64, State.setPC, State.advancePC, MemWidth.bytes, Memory.readSized, orderWord, grant]

theorem enter_effect (s : State) (save : SaveGrants s)
    (read : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (stable : (frameMem s 96).read64 (s.readReg64 .x0) = orderWord s) :
    runDecoded enterCode s = entered s := by
  have prologue : runDecoded (saveCode 96#64) s = enteredState s 96#64 :=
    enter_code s _ save.aligned save.saveAligned save.writes
  rw [enterCode, run_append]
  change runDecoded _ (runDecoded (saveCode 96#64) s) = _
  rw [prologue]
  let saved := enteredState s 96
  have adjust : (AddWithCarry64 (s.sp - 96#64) 18446744073709551535#64 true).1 = locals s := by
    change (AddWithCarry64 (s.sp - 96#64) (~~~80#64) true).1 = locals s
    rw [addWithCarry64_sub, BitVec.sub_sub]
    rfl
  let pre := (((saved.writeReg64 .sp (locals s)).writeReg64 .x19 (s.readReg64 .x1))).setPC (s.pc + 36#64)
  have head_effect : runDecoded [.addSubImm .W64 .SUB .sp .sp 80 false, mov .x19 .x1] saved = pre := by
    simp (config := {decide := true}) [runDecoded, pre, saved, enteredState, mov, execInstWithSvc,
      execAddSubImm, evalAddSub, execLogicalShift, evalLogical, shiftVal, shift64, State.setPC,
      State.advancePC, State.setMem, State.writeReg, State.writeReg64, State.readReg,
      State.readReg64, RegFile.read, RegFile.write, Reg.x1, Reg.x19, Reg.x29, Reg.xzr,
      BitVec.add_assoc, adjust]
  have reg : pre.readReg64 .x0 = s.readReg64 .x0 := by
    simp (config := {decide := true}) [pre, saved, enteredState, State.setPC, State.setMem,
      State.writeReg64, State.readReg64, RegFile.read, RegFile.write, Reg.x0, Reg.x19, Reg.x29]
  have mem : pre.mem = frameMem s 96 := rfl
  have ready : pre.mem.canRead (pre.readReg64 .x0) 8 = true := by
    rw [mem, reg]
    exact writeWords_canRead _ _ _ _ _ _ read
  change runDecoded ([.addSubImm .W64 .SUB .sp .sp 80 false, mov .x19 .x1] ++ [.ldr .W64 .X64 false .x20 (.Offset .x0 0)]) saved = _
  rw [run_append, head_effect]
  change execute _ pre = _
  rw [load_order _ ready]
  have value : orderWord pre = orderWord s := by rw [orderWord, reg, mem]; exact stable
  rw [value]
  simp [pre, saved, entered, State.advancePC, State.setPC, State.writeReg64, State.writeReg, BitVec.add_assoc]

theorem entered_fields (s : State) :
    (entered s).pc = s.pc + 40#64 ∧ (entered s).sp = locals s ∧
    (entered s).status = s.status ∧ (entered s).mem = frameMem s 96 ∧
    (entered s).readReg64 .x19 = s.readReg64 .x1 ∧ (entered s).readReg64 .x20 = orderWord s := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  all_goals simp (config := {decide := true}) [entered, State.readReg64, State.writeReg64,
    State.setPC, RegFile.read, RegFile.write, Reg.x19, Reg.x20]

end Crypto.Kzg.RootsOfUnity.Qualified.ARM64
