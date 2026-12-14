import Proofs.AES128CTR.ARM64Code
import Proofs.ARM64.ImportedArithmetic
import Proofs.HMACSHA256.ARM64Frame
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)
open Crypto.Keccak256.ARM64 (decodeChunk)

private def move (dst src : Arm64.Reg) : Arm64.Instr := .logicalShift .W64 .ORR dst .xzr src .LSL 0
private def constant (dst : Arm64.Reg) (value : BitVec 16) : Arm64.Instr := .moveWide .W64 .MOVZ dst value 0

def encryptSetup : List Arm64.Instr := [move .x19 .x0, move .x20 .x1]
def encryptDirectionDisplacement (mode : BitVec 16) : BitVec 64 :=
  if mode = 0#16 then 0xc78#64 else 0xc20#64

def bitsliceCallSetup (mode : BitVec 16) : List Arm64.Instr :=
  [move .x0 .x20, .adr false .x1 (encryptDirectionDisplacement mode)]
def initializeKeyIndex : Arm64.Instr := constant .x9 0#16
def initializeRound : Arm64.Instr := constant .x21 1#16
def sboxCallSetup : Arm64.Instr := move .x0 .x20

def mixCallSetup : List Arm64.Instr :=
  [move .x0 .x20, .addSubShift .W64 .ADD .x1 .x19 .x21 .LSL 6,
    .addSubImm .W64 .SUBS .xzr .x21 10#12 false, .condSelect .W64 .CSINC .x2 .xzr .xzr .EQ,
    .adr false .x3 0xc34#64, .addSubShift .W64 .ADD .x2 .x3 .x2 .LSL 3]

def encryptRoundControl : List Arm64.Instr :=
  [.addSubImm .W64 .ADD .x21 .x21 1#12 false, .addSubImm .W64 .SUBS .xzr .x21 10#12 false, .bCond .LS (-44#64)]

def encryptBitsliceCall : Arm64.Instr := .bl 0x84#64
def encryptSboxCall : Arm64.Instr := .bl 0x398#64
def encryptMixCall : Arm64.Instr := .bl 0x99c#64
def encryptUnbitsliceCall : Arm64.Instr := .bl 0x24#64

set_option maxRecDepth 4096 in
theorem encrypt_bound :
    (encrypt4Instructions.take 7).mapM decodeChunk = some (saveCode 96#64) ∧
    ((encrypt4Instructions.drop 7).take 5).mapM decodeChunk =
      some (encryptSetup ++ bitsliceCallSetup 0#16 ++ [encryptBitsliceCall]) ∧
    encrypt4Instructions[0x30 / 4]?.bind decodeChunk = some initializeKeyIndex ∧
    ((encrypt4Instructions.drop (0x50 / 4)).take 13).mapM decodeChunk =
      some ([initializeRound, sboxCallSetup, encryptSboxCall] ++ mixCallSetup ++ [encryptMixCall] ++ encryptRoundControl) ∧
    ((encrypt4Instructions.drop (0x84 / 4)).take 3).mapM decodeChunk = some (bitsliceCallSetup 1#16 ++ [encryptUnbitsliceCall]) ∧
    (encrypt4Instructions.drop (0x90 / 4)).mapM decodeChunk = some (restoreCode 96#64) := by
  decide +kernel

def scheduleRegister (s : Arm64.State) : BitVec 64 := s.readReg64 .x19
def blocksRegister (s : Arm64.State) : BitVec 64 := s.readReg64 .x20
def roundRegister (s : Arm64.State) : BitVec 64 := s.readReg64 .x21

theorem encrypt_prepare (s : Arm64.State) :
    let out := runDecoded encryptSetup s
    scheduleRegister out = s.readReg64 .x0 ∧ blocksRegister out = s.readReg64 .x1 ∧
      out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 8#64 := by
  simp [encryptSetup, move, runDecoded, scheduleRegister, blocksRegister, Arm64.execInstWithSvc,
    Arm64.evalLogical, Arm64.State.readReg, Arm64.State.writeReg, Arm64.shiftVal, Arm64.shift64, BitVec.add_assoc]

theorem bitslice_prepare (s : Arm64.State) (mode : BitVec 16) :
    let out := runDecoded (bitsliceCallSetup mode) s
    out.readReg64 .x0 = blocksRegister s ∧ out.readReg64 .x1 = s.pc + 4#64 + encryptDirectionDisplacement mode ∧
      scheduleRegister out = scheduleRegister s ∧ blocksRegister out = blocksRegister s ∧
      out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 8#64 := by
  simp [bitsliceCallSetup, move, runDecoded, scheduleRegister, blocksRegister, Arm64.execInstWithSvc,
    Arm64.execMoveWide, Arm64.evalLogical, Arm64.State.readReg, Arm64.State.writeReg, Arm64.shiftVal, Arm64.shift64,
    BitVec.add_assoc]

theorem sbox_prepare (s : Arm64.State) :
    let out := runDecoded [sboxCallSetup] s
    out.readReg64 .x0 = blocksRegister s ∧ scheduleRegister out = scheduleRegister s ∧
      blocksRegister out = blocksRegister s ∧ roundRegister out = roundRegister s ∧
      out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 4#64 := by
  simp [sboxCallSetup, move, runDecoded, scheduleRegister, blocksRegister, roundRegister, Arm64.execInstWithSvc,
    Arm64.evalLogical, Arm64.State.readReg, Arm64.State.writeReg, Arm64.shiftVal, Arm64.shift64]

theorem call_step (s : Arm64.State) (displacement : BitVec 64) :
    runDecoded [.bl displacement] s = (s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + displacement) := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1850000 in
theorem mix_prepare (s : Arm64.State) (round : Fin 10)
    (index : roundRegister s = BitVec.ofNat 64 (round.val + 1)) :
    let out := runDecoded mixCallSetup s
    out.readReg64 .x0 = blocksRegister s ∧
      out.readReg64 .x1 = scheduleRegister s + BitVec.ofNat 64 (64 * (round.val + 1)) ∧
      out.readReg64 .x2 = s.pc + 0xc44#64 + (if round.val = 9 then 0#64 else 8#64) ∧
      scheduleRegister out = scheduleRegister s ∧ blocksRegister out = blocksRegister s ∧
      roundRegister out = roundRegister s ∧ out.mem = s.mem ∧ out.sp = s.sp ∧
      out.status = s.status ∧ out.pc = s.pc + 24#64 := by
  fin_cases round <;> simp [roundRegister, Arm64.State.readReg64, Arm64.RegFile.read] at index
  all_goals
    simp (config := {decide := true}) [mixCallSetup, move, runDecoded, blocksRegister, scheduleRegister,
      roundRegister, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.execAddSubShift, Arm64.execCondSelect,
      Arm64.evalAddSub, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.ConditionHolds,
      Arm64.State.setPState, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.advancePC,
      Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write,
      addWithCarry64_add, index, BitVec.add_assoc]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1850000 in
theorem encrypt_round_control_effect (s : Arm64.State) (round : Fin 10)
    (index : roundRegister s = BitVec.ofNat 64 (round.val + 1)) :
    let out := runDecoded encryptRoundControl s
    roundRegister out = BitVec.ofNat 64 (round.val + 2) ∧ scheduleRegister out = scheduleRegister s ∧
      blocksRegister out = blocksRegister s ∧ out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status ∧
      out.pc = (if round.val = 9 then s.pc + 12#64 else s.pc - 36#64) := by
  fin_cases round <;> simp [roundRegister, Arm64.State.readReg64, Arm64.RegFile.read] at index
  all_goals
    simp (config := {decide := true}) [encryptRoundControl, runDecoded, blocksRegister, scheduleRegister, roundRegister,
      Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.ConditionHolds, Arm64.State.setPState,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.advancePC, Arm64.State.setPC, Arm64.State.readReg64,
      Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add, index,
      BitVec.sub_eq_add_neg, BitVec.add_assoc]

end Crypto.AES128CTR.ARM64
