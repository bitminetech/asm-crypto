import Models.SHA512BlocksImage
import Proofs.SHA512Block.ARM64FirstRound

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine)
open Crypto.Reference.SHA512Block (State Word round bigSigma0 bigSigma1 choose majority)
open Crypto.SHA512Block (majority_xor)

def previousRole : Arm64.Reg → Arm64.Reg
  | .x5 => .x12 | .x6 => .x5 | .x7 => .x6 | .x8 => .x7
  | .x9 => .x8 | .x10 => .x9 | .x11 => .x10 | .x12 => .x11
  | r => r

def roundRole : Nat → Arm64.Reg → Arm64.Reg
  | 0 => id
  | n + 1 => fun r => roundRole n (previousRole r)

def renameInstruction (n : Nat) (i : Arm64.Instr) : Arm64.Instr :=
  let r := roundRole n
  match i with
  | .addSubShift sz op d a b shift amount => .addSubShift sz op (r d) (r a) (r b) shift amount
  | .logicalShift sz op d a b shift amount => .logicalShift sz op (r d) (r a) (r b) shift amount
  | .extr sz d a b amount => .extr sz (r d) (r a) (r b) amount
  | rest => rest

def renameCode (n : Nat) (code : List Arm64.Instr) := code.map (renameInstruction n)

def groupRound (n : Nat) := renameCode n firstRound

def groupImage (n : Nat) := (Crypto.SHA512Blocks.Image.ARM64.drop (34 + 22 * n)).take 22

set_option maxRecDepth 8192 in
theorem groupRound_decodes :
    ∀ n : Fin 8, checkStraightLine (routineImage (groupImage n.val)) 0 (groupRound n.val) = true := by
  decide +kernel

def workingStateAt (n : Nat) (s : Arm64.State) : State :=
  let read r := s.readReg64 (roundRole n r)
  ⟨read .x5, read .x6, read .x7, read .x8, read .x9, read .x10, read .x11, read .x12⟩

private theorem workingState_next (n : Nat) (s : Arm64.State) :
    workingStateAt (n + 1) s = rotatedState (workingStateAt n s) := by rfl

private theorem run_append (xs ys : List Arm64.Instr) (s : Arm64.State) :
    runDecoded (xs ++ ys) s = runDecoded ys (runDecoded xs s) := by
  induction xs generalizing s <;> simp_all [runDecoded]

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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem words_state (n : Fin 8) (s : Arm64.State)
    (k : s.mem.canRead (s.readReg64 .x3) 8 = true)
    (w : s.mem.canRead (s.readReg64 .x4) 8 = true) :
    workingStateAt n.val (runDecoded (renameCode n.val wordsCode) s) =
      {workingStateAt n.val s with h := (workingStateAt n.val s).h + currentConstant s + currentMessage s} := by
  simp (config := {decide := true}) only [Arm64.State.readReg64, Arm64.RegFile.read, ↓reduceIte] at k w
  fin_cases n <;> simp (config := {decide := true}) [wordsCode, workingStateAt, renameCode, renameInstruction, roundRole, previousRole, currentConstant, currentMessage,
    runDecoded, Arm64.execInstWithSvc, Arm64.execLdr, Arm64.evalAddrMode, Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.Memory.readSized, Arm64.State.writeReg,
    Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.State.advancePC, Arm64.RegFile.write, Arm64.RegFile.read,
    Arm64.State.readReg, Arm64.execAddSubShift, Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64,
    addWithCarry64_add, Arm64.Reg.x3, Arm64.Reg.x4, k, w]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem sigma1_state (n : Fin 8) (s : Arm64.State) :
    workingStateAt n.val (runDecoded (renameCode n.val sigma1Code) s) =
      {workingStateAt n.val s with h := (workingStateAt n.val s).h + bigSigma1 (workingStateAt n.val s).e} := by
  fin_cases n <;> simp (config := {decide := true}) [sigma1Code, workingStateAt, renameCode, renameInstruction, roundRole, previousRole, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLogicalShift, Arm64.evalLogical, Arm64.execAddSubShift, Arm64.evalAddSub,
    Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg, addWithCarry64_add,
    bigSigma1, extr_self14]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem choose_state (n : Fin 8) (s : Arm64.State) :
    let a := workingStateAt n.val s
    let h := a.h + choose a.e a.f a.g
    workingStateAt n.val (runDecoded (renameCode n.val chooseCode) s) = {a with h, d := a.d + h} := by
  fin_cases n <;> simp (config := {decide := true}) [chooseCode, workingStateAt, renameCode, renameInstruction, roundRole, previousRole, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLogicalShift, Arm64.evalLogical, Arm64.execAddSubShift, Arm64.evalAddSub,
    Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg, addWithCarry64_add,
    choose, BitVec.and_comm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem sigma0_state (n : Fin 8) (s : Arm64.State) :
    workingStateAt n.val (runDecoded (renameCode n.val sigma0Code) s) =
      {workingStateAt n.val s with h := (workingStateAt n.val s).h + bigSigma0 (workingStateAt n.val s).a} := by
  fin_cases n <;> simp (config := {decide := true}) [sigma0Code, workingStateAt, renameCode, renameInstruction, roundRole, previousRole, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLogicalShift, Arm64.evalLogical, Arm64.execAddSubShift, Arm64.evalAddSub,
    Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg, addWithCarry64_add,
    bigSigma0, extr_self28]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem majority_state (n : Fin 8) (s : Arm64.State) :
    let a := workingStateAt n.val s
    workingStateAt n.val (runDecoded (renameCode n.val majorityCode) s) = {a with h := a.h + majority a.a a.b a.c} := by
  fin_cases n <;> simp (config := {decide := true}) [majorityCode, workingStateAt, renameCode, renameInstruction, roundRole, previousRole, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLogicalShift, Arm64.evalLogical, Arm64.execAddSubShift, Arm64.evalAddSub,
    Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg, addWithCarry64_add,
    majority_xor]


theorem groupRound_state (n : Fin 8) (s : Arm64.State)
    (k : s.mem.canRead (s.readReg64 .x3) 8 = true)
    (w : s.mem.canRead (s.readReg64 .x4) 8 = true) :
    workingStateAt (n.val + 1) (runDecoded (groupRound n.val) s) =
      round (currentMessage s) (currentConstant s) (workingStateAt n.val s) := by
  rw [workingState_next]
  simp only [groupRound, renameCode, firstRound, List.map_append, run_append]
  change rotatedState (workingStateAt n.val (runDecoded (renameCode n.val majorityCode)
    (runDecoded (renameCode n.val sigma0Code) (runDecoded (renameCode n.val chooseCode)
      (runDecoded (renameCode n.val sigma1Code) (runDecoded (renameCode n.val wordsCode) s)))))) = _
  simp only [majority_state, sigma0_state, choose_state, sigma1_state, words_state _ _ k w,
    rotatedState, round]
  congr 1 <;> ac_rfl

end Crypto.SHA512Block.ARM64
