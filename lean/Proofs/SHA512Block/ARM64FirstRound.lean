import Models.SHA512BlocksImage
import Models.SHA512SeedImage
import Proofs.Poly1305.ARM64Replay
import Proofs.SHA512Block.RoundAlgebra

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine)
open Crypto.Reference.SHA512Block (State Word round bigSigma0 bigSigma1 choose majority)
open Crypto.SHA512Block (majority_xor)

def wordsCode : List Arm64.Instr :=
  [.ldr .W64 .X64 false .x13 (.PostIndex .x3 8#64),
    .ldr .W64 .X64 false .x14 (.PostIndex .x4 8#64),
    .addSubShift .W64 .ADD .x12 .x12 .x13 .LSL 0,
    .addSubShift .W64 .ADD .x12 .x12 .x14 .LSL 0]

def sigma1Code : List Arm64.Instr :=
  [.extr .W64 .x13 .x9 .x9 14,
    .logicalShift .W64 .EOR .x13 .x13 .x9 .ROR 18,
    .logicalShift .W64 .EOR .x13 .x13 .x9 .ROR 41,
    .addSubShift .W64 .ADD .x12 .x12 .x13 .LSL 0]

def chooseCode : List Arm64.Instr :=
  [.logicalShift .W64 .AND .x13 .x9 .x10 .LSL 0,
    .logicalShift .W64 .BIC .x14 .x11 .x9 .LSL 0,
    .logicalShift .W64 .EOR .x13 .x13 .x14 .LSL 0,
    .addSubShift .W64 .ADD .x12 .x12 .x13 .LSL 0,
    .addSubShift .W64 .ADD .x8 .x8 .x12 .LSL 0]

def sigma0Code : List Arm64.Instr :=
  [.extr .W64 .x13 .x5 .x5 28,
    .logicalShift .W64 .EOR .x13 .x13 .x5 .ROR 34,
    .logicalShift .W64 .EOR .x13 .x13 .x5 .ROR 39,
    .addSubShift .W64 .ADD .x12 .x12 .x13 .LSL 0]

def majorityCode : List Arm64.Instr :=
  [.logicalShift .W64 .EOR .x13 .x5 .x6 .LSL 0,
    .logicalShift .W64 .AND .x13 .x13 .x7 .LSL 0,
    .logicalShift .W64 .AND .x14 .x5 .x6 .LSL 0,
    .logicalShift .W64 .EOR .x13 .x13 .x14 .LSL 0,
    .addSubShift .W64 .ADD .x12 .x12 .x13 .LSL 0]

def firstRound := wordsCode ++ sigma1Code ++ chooseCode ++ sigma0Code ++ majorityCode

def firstRoundImage := (Crypto.SHA512Blocks.Image.ARM64.drop (0x88 / 4)).take 22

set_option maxRecDepth 8192 in
theorem firstRound_decodes : checkStraightLine (routineImage firstRoundImage) 0 firstRound = true := by
  decide +kernel

def workingState (s : Arm64.State) : State :=
  ⟨s.readReg64 .x5, s.readReg64 .x6, s.readReg64 .x7, s.readReg64 .x8,
   s.readReg64 .x9, s.readReg64 .x10, s.readReg64 .x11, s.readReg64 .x12⟩

def rotatedState (s : State) : State := ⟨s.h, s.a, s.b, s.c, s.d, s.e, s.f, s.g⟩
def currentConstant (s : Arm64.State) : Word := s.mem.read64 (s.readReg64 .x3)
def currentMessage (s : Arm64.State) : Word := s.mem.read64 (s.readReg64 .x4)

private theorem run_append (xs ys : List Arm64.Instr) (s : Arm64.State) :
    runDecoded (xs ++ ys) s = runDecoded ys (runDecoded xs s) := by
  induction xs generalizing s <;> simp_all [runDecoded]

set_option maxRecDepth 4096 in
private theorem words_state (s : Arm64.State)
    (k : s.mem.canRead (s.readReg64 .x3) 8 = true)
    (w : s.mem.canRead (s.readReg64 .x4) 8 = true) :
    workingState (runDecoded wordsCode s) =
      {workingState s with h := (workingState s).h + currentConstant s + currentMessage s} := by
  simp (config := {decide := true}) only [Arm64.State.readReg64, Arm64.RegFile.read, ↓reduceIte] at k w
  simp (config := {decide := true}) [wordsCode, workingState, currentConstant, currentMessage,
    runDecoded, Arm64.execInstWithSvc, Arm64.execLdr, Arm64.evalAddrMode, Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.Memory.readSized, Arm64.State.writeReg,
    Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.State.advancePC, Arm64.RegFile.write, Arm64.RegFile.read,
    Arm64.State.readReg, Arm64.execAddSubShift, Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64,
    addWithCarry64_add, Arm64.Reg.x3, Arm64.Reg.x4, k, w]

private theorem extr_self14 (x : BitVec 64) :
    (((x ++ x) : BitVec 128) >>> (14 : Nat)).truncate 64 = x.rotateRight 14 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i inside
  rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, BitVec.getLsbD_rotateRight_of_lt (by decide)]
  by_cases low : i < 64 - 14
  · simp [inside, low, Nat.add_comm]
  · have outside : ¬i + 14 < 64 := by omega
    have index : i + 14 - 64 = i - (64 - 14) := by omega
    simp [inside, low, outside, index, Nat.add_comm]

private theorem extr_self28 (x : BitVec 64) :
    (((x ++ x) : BitVec 128) >>> (28 : Nat)).truncate 64 = x.rotateRight 28 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i inside
  rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, BitVec.getLsbD_rotateRight_of_lt (by decide)]
  by_cases low : i < 64 - 28
  · simp [inside, low, Nat.add_comm]
  · have outside : ¬i + 28 < 64 := by omega
    have index : i + 28 - 64 = i - (64 - 28) := by omega
    simp [inside, low, outside, index, Nat.add_comm]

set_option maxRecDepth 4096 in
private theorem sigma1_state (s : Arm64.State) :
    workingState (runDecoded sigma1Code s) =
      {workingState s with h := (workingState s).h + bigSigma1 (workingState s).e} := by
  simp (config := {decide := true}) [sigma1Code, workingState, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLogicalShift, Arm64.evalLogical, Arm64.execAddSubShift, Arm64.evalAddSub,
    Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg, addWithCarry64_add,
    bigSigma1, extr_self14]

set_option maxRecDepth 4096 in
private theorem choose_state (s : Arm64.State) :
    let a := workingState s
    let h := a.h + choose a.e a.f a.g
    workingState (runDecoded chooseCode s) = {a with h, d := a.d + h} := by
  simp (config := {decide := true}) [chooseCode, workingState, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLogicalShift, Arm64.evalLogical, Arm64.execAddSubShift, Arm64.evalAddSub,
    Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg, addWithCarry64_add,
    choose, BitVec.and_comm]

set_option maxRecDepth 4096 in
private theorem sigma0_state (s : Arm64.State) :
    workingState (runDecoded sigma0Code s) =
      {workingState s with h := (workingState s).h + bigSigma0 (workingState s).a} := by
  simp (config := {decide := true}) [sigma0Code, workingState, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLogicalShift, Arm64.evalLogical, Arm64.execAddSubShift, Arm64.evalAddSub,
    Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg, addWithCarry64_add,
    bigSigma0, extr_self28]

set_option maxRecDepth 4096 in
private theorem majority_state (s : Arm64.State) :
    let a := workingState s
    workingState (runDecoded majorityCode s) = {a with h := a.h + majority a.a a.b a.c} := by
  simp (config := {decide := true}) [majorityCode, workingState, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLogicalShift, Arm64.evalLogical, Arm64.execAddSubShift, Arm64.evalAddSub,
    Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg, addWithCarry64_add,
    majority_xor]

theorem firstRound_state (s : Arm64.State)
    (k : s.mem.canRead (s.readReg64 .x3) 8 = true)
    (w : s.mem.canRead (s.readReg64 .x4) 8 = true) :
    rotatedState (workingState (runDecoded firstRound s)) =
      round (currentMessage s) (currentConstant s) (workingState s) := by
  simp only [firstRound, run_append, majority_state, sigma0_state, choose_state, sigma1_state,
    words_state _ k w, rotatedState, round]
  congr 1 <;> ac_rfl

end Crypto.SHA512Block.ARM64
