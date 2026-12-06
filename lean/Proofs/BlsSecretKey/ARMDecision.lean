import Proofs.BlsSecretKey.Arithmetic
import Proofs.BlsSecretKey.ARMCode

namespace Crypto.BlsSecretKey.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded trace_read_write_reg64)
open Crypto.P256.ModAdd (Word Words subWord subLimbs)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrFromDigest (digestWords reverse_load_word)

def inputRegs (s : State) : Words :=
  ⟨s.readReg64 .x9, s.readReg64 .x10, s.readReg64 .x11, s.readReg64 .x12⟩

def modulusRegs (s : State) : Words :=
  ⟨s.readReg64 .x13, s.readReg64 .x14, s.readReg64 .x15, s.readReg64 .x16⟩

def loaded (s : State) : State :=
  let words := digestWords s.mem (s.readReg64 .x0)
  let lower := (s.writeReg64 .x9 words.low).writeReg64 .x10 words.midLow
  let upper := (lower.writeReg64 .x11 words.midHigh).writeReg64 .x12 words.high
  upper.setPC (s.pc + 24#64)

def Reads (m : Memory) (base : Word) :=
  ∀ i : Fin 4, m.canRead (base + BitVec.ofNat 64 (8 * i.val)) 8 = true

set_option maxRecDepth 11000 in
set_option maxHeartbeats 3300000 in
theorem load_key (s : State) (readable : Reads s.mem (s.readReg64 .x0)) :
    runDecoded loadKey s = loaded s := by
  have h0 := readable 0
  have h1 := readable 1
  have h2 := readable 2
  have h3 := readable 3
  simp (config := {decide := true}) [Reg.x0, State.readReg64, RegFile.read] at h0 h1 h2 h3
  simp (config := {decide := true}) [loadKey, loaded, runDecoded, execInstWithSvc, execLdp, execDataProc1,
    checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, evalAddrMode, Memory.readSized,
    State.writeReg, State.readReg, State.writeReg64, State.readReg64, State.setPC, State.advancePC,
    RegFile.read, RegFile.write, Reg.x0, Reg.x9, Reg.x10, Reg.x11, Reg.x12,
    digestWords, ← reverse_load_word, h0, h1, h2, h3, BitVec.add_assoc]
  try funext i
  all_goals simp_all

theorem combined (s : State) :
    runDecoded combine s = (
      let low := s.writeReg64 .x13 ((inputRegs s).low ||| (inputRegs s).midLow)
      let high := low.writeReg64 .x14 ((inputRegs s).midHigh ||| (inputRegs s).high)
      (high.writeReg64 .x17 (anyWord (inputRegs s))).setPC (s.pc + 12#64)) := by
  simp (config := {decide := true}) [combine, inputRegs, anyWord, runDecoded, execInstWithSvc, execLogicalShift,
    evalLogical, shiftVal, shift64, State.readReg, State.readReg64, State.writeReg, State.writeReg64,
    State.setPC, State.advancePC, RegFile.read, RegFile.write, BitVec.add_assoc]

def tableFrom (s : State) : Word := s.pc + BitVec.ofInt 64 (modulusOffset - 0x24)

def modulusLoaded (s : State) : State :=
  let words := readLimbs s.mem (tableFrom s)
  let lower := (s.writeReg64 .x13 words.low).writeReg64 .x14 words.midLow
  let upper := (lower.writeReg64 .x15 words.midHigh).writeReg64 .x16 words.high
  upper.setPC (s.pc + 12#64)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3400000 in
theorem load_modulus (s : State) (readable : Reads s.mem (tableFrom s)) :
    runDecoded loadModulus s = modulusLoaded s := by
  have h0 := readable 0
  have h1 := readable 1
  have h2 := readable 2
  have h3 := readable 3
  simp (config := {decide := true}) [tableFrom, loadModulus, modulusLoaded, readLimbs, runDecoded, execInstWithSvc,
    execLdp, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, evalAddrMode, Memory.readSized,
    State.writeReg, State.readReg, State.writeReg64, State.readReg64, State.setPC, State.advancePC,
    RegFile.read, RegFile.write, BitVec.add_assoc] at *
  all_goals simp_all [BitVec.add_assoc]

private theorem sub_carry (a b : Word) (carry : Bool) :
    (AddWithCarry64 a (~~~b) carry).2.c = !(subWord a b (!carry)).2 := by
  simpa only [Bool.not_not] using (Crypto.P256.ModAdd.ARM64.subtract_with_borrow a b (!carry)).2

structure Flags (s out : State) : Prop where
  carry : out.pstate.c = !(subLimbs (inputRegs s) (modulusRegs s)).2
  registers : out.regs = s.regs
  stack : out.sp = s.sp
  memory : out.mem = s.mem
  running : out.status = s.status
  pc : out.pc = s.pc + 16#64

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3500000 in
theorem compared (s : State) : Flags s (runDecoded compare s) := by
  constructor <;> simp (config := {decide := true})
    [compare, runDecoded, execInstWithSvc, execAddSubCarry, execAddSubShift, evalAddSub, shiftVal,
      shift64, State.readReg, State.writeReg, trace_read_write_reg64, inputRegs, modulusRegs,
      subLimbs, Reg.xzr, sub_carry, State.readReg64, RegFile.read, State.setPState, State.advancePC, BitVec.add_assoc]

theorem selected (s : State) :
    runDecoded select s = (s.writeReg64 .x17 (if s.pstate.c then 0 else s.readReg64 .x17)).setPC (s.pc + 4#64) := by
  cases h : s.pstate.c <;> simp (config := {decide := true}) [select, runDecoded, execInstWithSvc, execCondSelect,
    ConditionHolds, State.advancePC, State.setPC, State.readReg64, State.readReg, State.writeReg64, State.writeReg, h]

theorem branch (s : State) :
    runDecoded [failIfZero] s =
      s.setPC (s.pc + if s.readReg64 .x17 = 0#64 then 0x14#64 else 4#64) := by
  by_cases h : s.readReg64 .x17 = 0#64
  · have read : s.readReg .W64 .x17 = 0#64 := by simpa [State.readReg64, State.readReg] using h
    simp [failIfZero, runDecoded, execInstWithSvc, read, h, State.advancePC, State.setPC]
  · have read : s.readReg .W64 .x17 ≠ 0#64 := by simpa [State.readReg64, State.readReg] using h
    simp [failIfZero, runDecoded, execInstWithSvc, read, h, State.advancePC, State.setPC]

end Crypto.BlsSecretKey.ARM64
