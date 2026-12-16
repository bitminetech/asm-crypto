import Proofs.KzgCosetFft.ARMCode
import Proofs.KzgFrPow.ARMSetup

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

namespace Crypto.Kzg.CosetFft.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation address_delta loaded_fetch_of_fetch)
open Crypto.ARM64.Linked (LinkedExecution replay_linked Operation)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Kzg.FrPow.ARM64 (SaveGrants)
open Crypto.HMACSHA256.ARM64 (enteredState enter_code frameMem saveCode decodedEvents)
open Crypto.Poly1305.ARM64 (run_append call_state fragment_replay checkStraightLine_permitted decodeAt)
open Crypto.X25519.Mul.ARM64 (mov movz)


def saved (s : State) : State :=
  (((((enteredState s 96).writeReg64 .x19 (s.readReg64 .x0)).writeReg64 .x20 (s.readReg64 .x1)).writeReg64
   .x21 (s.readReg64 .x2)).writeReg64 .x22 (s.readReg64 .x3)).setPC (s.pc + 44#64)

def dispatched (s : State) (inv : Bool) : State :=
  ((saved s).writeReg64 .x9 (if inv then 1#64 else 0#64)).setPC
    (s.pc + (if inv then 84#64 else 52#64))

theorem setup (s : State) (save : SaveGrants s) :
    runDecoded (saveCode 96 ++ [mov .x19 .x0,mov .x20 .x1,mov .x21 .x2,mov .x22 .x3]) s = saved s := by
  rw [run_append, enter_code s 96 save.aligned save.saveAligned save.writes]
  simp (config := {decide := true}) [saved, runDecoded, execute, mov, execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64,
    State.writeReg, State.readReg, State.writeReg64, State.readReg64, State.setMem,
    State.advancePC, State.setPC, RegFile.read, RegFile.write, Reg.x20, Reg.x29, Reg.x19, Reg.x0, Reg.x1, Reg.xzr,
    Reg.x21, Reg.x22, Reg.x2, Reg.x3, enteredState, BitVec.add_assoc]

def readFlag : Instr := .ldr .W64 .X64 false .x9 (.Offset .x3 0)

theorem read_effect (s : State) (readable : s.mem.canRead (s.readReg64 .x3) 8 = true) :
    execute readFlag s = (s.writeReg64 .x9 (s.mem.read64 (s.readReg64 .x3))).advancePC := by
  simp only [Reg.x3] at readable
  simp (config := {decide := true}) [readFlag, execute, execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, State.writeReg, Memory.readSized, Reg.x3, Reg.x9, readable]

theorem enter_effect (s : State) (save : SaveGrants s) (inv : Bool)
    (read : (frameMem s 96).canRead (s.readReg64 .x3) 8 = true)
    (flag : (frameMem s 96).read64 (s.readReg64 .x3) = if inv then 1#64 else 0#64) :
    runDecoded enterCode s = ((saved s).writeReg64 .x9 (if inv then 1#64 else 0#64)).advancePC := by
  have arg : (saved s).readReg64 .x3 = s.readReg64 .x3 := by
    simp (config := {decide := true}) [saved,enteredState,State.writeReg64,State.readReg64,State.setMem,State.setPC,
      RegFile.read, RegFile.write, Reg.x20, Reg.x29, Reg.x19, Reg.x21, Reg.x22, Reg.x3]
  have mem : (saved s).mem = frameMem s 96 := rfl
  have code : enterCode = (saveCode 96 ++ [mov .x19 .x0,mov .x20 .x1,mov .x21 .x2,mov .x22 .x3]) ++ [readFlag] := rfl
  rw [code,run_append,setup s save]
  change execute readFlag _ = _
  rw [read_effect _ (by rw [arg,mem];exact read),arg,mem,flag]

theorem dispatch_effect (s : State) (inv : Bool) :
    execute branch (((saved s).writeReg64 .x9 (if inv then 1#64 else 0#64)).advancePC) = dispatched s inv := by
  cases inv <;> simp (config := {decide := true}) [execute,branch,execInstWithSvc,State.advancePC,State.setPC,State.readReg,
    State.readReg64,State.writeReg64,RegFile.read,RegFile.write,Reg.x9,dispatched,BitVec.add_assoc,saved]

def firstShiftReady (base : Word) (s : State) := (s.writeReg64 .x2 (inputAddress base arm64ForwardFactor)).setPC (base + 56#64)

theorem firstShift_effect (base : Word) (s : State) (pc : s.pc = base + 52#64) :
    runDecoded firstShift s = firstShiftReady base s := by
  simp (config := {decide := true}) [firstShift,firstShiftReady,runDecoded, execute, mov, inputPointer, inputAddress, execInstWithSvc,
    execLogicalShift,evalLogical,shiftVal,shift64,State.writeReg,State.readReg,State.writeReg64,State.readReg64,
    State.advancePC,State.setPC,RegFile.read,RegFile.write,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x19,Reg.x20,
    Reg.x21,Reg.x22,Reg.xzr,pc,BitVec.add_assoc]
  all_goals rfl

def secondFftReady (base : Word) (s : State) := ((((s.writeReg64 .x0 (s.readReg64 .x19)).writeReg64 .x1 (s.readReg64 .x20)).writeReg64 .x2 (s.readReg64 .x21)).writeReg64 .x3 (s.readReg64 .x22)).setPC (base + 76#64)

theorem secondFft_effect (base : Word) (s : State) (pc : s.pc = base + 60#64) :
    runDecoded secondFft s = secondFftReady base s := by
  simp (config := {decide := true}) [secondFft,secondFftReady,runDecoded, execute, mov, inputPointer, inputAddress, execInstWithSvc,
    execLogicalShift,evalLogical,shiftVal,shift64,State.writeReg,State.readReg,State.writeReg64,State.readReg64,
    State.advancePC,State.setPC,RegFile.read,RegFile.write,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x19,Reg.x20,
    Reg.x21,Reg.x22,Reg.xzr,pc,BitVec.add_assoc]
  all_goals rfl

def secondShiftReady (base : Word) (s : State) := (((s.writeReg64 .x0 (s.readReg64 .x19)).writeReg64 .x1 (s.readReg64 .x20)).writeReg64 .x2 (inputAddress base arm64InverseFactor)).setPC (base + 100#64)

theorem secondShift_effect (base : Word) (s : State) (pc : s.pc = base + 88#64) :
    runDecoded secondShift s = secondShiftReady base s := by
  simp (config := {decide := true}) [secondShift,secondShiftReady,runDecoded, execute, mov, inputPointer, inputAddress, execInstWithSvc,
    execLogicalShift,evalLogical,shiftVal,shift64,State.writeReg,State.readReg,State.writeReg64,State.readReg64,
    State.advancePC,State.setPC,RegFile.read,RegFile.write,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x19,Reg.x20,
    Reg.x21,Reg.x22,Reg.xzr,pc,BitVec.add_assoc]
  all_goals rfl

end Crypto.Kzg.CosetFft.ARM64
