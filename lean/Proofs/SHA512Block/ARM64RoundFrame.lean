import Proofs.SHA512Block.ARM64RoundGroup

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)

structure RoundFrame (s out : Arm64.State) (bytes : Nat) (advance : BitVec 64) : Prop where
  memory : out.mem = s.mem
  status : out.status = s.status
  pc : out.pc = s.pc + BitVec.ofNat 64 bytes
  schedule : out.readReg64 .x4 = s.readReg64 .x4 + advance
  constants : out.readReg64 .x3 = s.readReg64 .x3 + advance
  hash : out.readReg64 .x0 = s.readReg64 .x0
  source : out.readReg64 .x1 = s.readReg64 .x1
  blocks : out.readReg64 .x2 = s.readReg64 .x2
  counter : out.readReg64 .x15 = s.readReg64 .x15
  stack : out.sp = s.sp

theorem RoundFrame.append {s mid out : Arm64.State} {a b : Nat} {x y : BitVec 64}
    (front : RoundFrame s mid a x) (back : RoundFrame mid out b y) :
    RoundFrame s out (a + b) (x + y) := by
  refine ⟨back.memory.trans front.memory, back.status.trans front.status, ?_,
    ?_, ?_, back.hash.trans front.hash, back.source.trans front.source,
    back.blocks.trans front.blocks, back.counter.trans front.counter, back.stack.trans front.stack⟩
  · rw [back.pc, front.pc, BitVec.add_assoc, BitVec.ofNat_add]
  · rw [back.schedule, front.schedule, BitVec.add_assoc]
  · rw [back.constants, front.constants, BitVec.add_assoc]

private theorem run_append (xs ys : List Arm64.Instr) (s : Arm64.State) :
    runDecoded (xs ++ ys) s = runDecoded ys (runDecoded xs s) := by
  induction xs generalizing s <;> simp_all [runDecoded]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem words_frame (n : Fin 8) (s : Arm64.State)
    (k : s.mem.canRead (s.readReg64 .x3) 8 = true)
    (w : s.mem.canRead (s.readReg64 .x4) 8 = true) :
    RoundFrame s (runDecoded (renameCode n.val wordsCode) s) 16 8#64 := by
  simp (config := {decide := true}) only [Arm64.State.readReg64, Arm64.RegFile.read, ↓reduceIte] at k w
  fin_cases n <;> constructor <;>
    simp (config := {decide := true}) [wordsCode, renameCode, renameInstruction, roundRole, previousRole,
      runDecoded, Arm64.execInstWithSvc, Arm64.execLdr, Arm64.evalAddrMode, Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.Memory.readSized, Arm64.State.writeReg,
      Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.State.advancePC, Arm64.RegFile.write, Arm64.RegFile.read,
      Arm64.State.readReg, Arm64.execAddSubShift, Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64,
      addWithCarry64_add, Arm64.Reg.x3, Arm64.Reg.x4, k, w, BitVec.add_assoc]

private def arithmeticCode := sigma1Code ++ chooseCode ++ sigma0Code ++ majorityCode

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem sigma1_frame (n : Fin 8) (s : Arm64.State) :
    RoundFrame s (runDecoded (renameCode n.val sigma1Code) s) 16 0#64 := by
  fin_cases n <;> constructor <;>
    simp (config := {decide := true}) [sigma1Code, renameCode, renameInstruction, roundRole,
      previousRole, runDecoded, Arm64.execInstWithSvc, Arm64.State.readReg, Arm64.State.writeReg,
      Arm64.State.advancePC, Arm64.State.writeReg64, Arm64.State.readReg64,
      Arm64.RegFile.read, Arm64.RegFile.write, Arm64.execLogicalShift, Arm64.evalLogical,
      Arm64.execAddSubShift, Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64,
      addWithCarry64_add, BitVec.add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem choose_frame (n : Fin 8) (s : Arm64.State) :
    RoundFrame s (runDecoded (renameCode n.val chooseCode) s) 20 0#64 := by
  fin_cases n <;> constructor <;>
    simp (config := {decide := true}) [chooseCode, renameCode, renameInstruction, roundRole,
      previousRole, runDecoded, Arm64.execInstWithSvc, Arm64.State.readReg, Arm64.State.writeReg,
      Arm64.State.advancePC, Arm64.State.writeReg64, Arm64.State.readReg64,
      Arm64.RegFile.read, Arm64.RegFile.write, Arm64.execLogicalShift, Arm64.evalLogical,
      Arm64.execAddSubShift, Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64,
      addWithCarry64_add, BitVec.add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem sigma0_frame (n : Fin 8) (s : Arm64.State) :
    RoundFrame s (runDecoded (renameCode n.val sigma0Code) s) 16 0#64 := by
  fin_cases n <;> constructor <;>
    simp (config := {decide := true}) [sigma0Code, renameCode, renameInstruction, roundRole,
      previousRole, runDecoded, Arm64.execInstWithSvc, Arm64.State.readReg, Arm64.State.writeReg,
      Arm64.State.advancePC, Arm64.State.writeReg64, Arm64.State.readReg64,
      Arm64.RegFile.read, Arm64.RegFile.write, Arm64.execLogicalShift, Arm64.evalLogical,
      Arm64.execAddSubShift, Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64,
      addWithCarry64_add, BitVec.add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem majority_frame (n : Fin 8) (s : Arm64.State) :
    RoundFrame s (runDecoded (renameCode n.val majorityCode) s) 20 0#64 := by
  fin_cases n <;> constructor <;>
    simp (config := {decide := true}) [majorityCode, renameCode, renameInstruction, roundRole,
      previousRole, runDecoded, Arm64.execInstWithSvc, Arm64.State.readReg, Arm64.State.writeReg,
      Arm64.State.advancePC, Arm64.State.writeReg64, Arm64.State.readReg64,
      Arm64.RegFile.read, Arm64.RegFile.write, Arm64.execLogicalShift, Arm64.evalLogical,
      Arm64.execAddSubShift, Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64,
      addWithCarry64_add, BitVec.add_assoc]

private theorem arithmetic_frame (n : Fin 8) (s : Arm64.State) :
    RoundFrame s (runDecoded (renameCode n.val arithmeticCode) s) 72 0#64 := by
  simp only [renameCode, arithmeticCode, List.map_append, run_append]
  let afterSigma1 := runDecoded (renameCode n.val sigma1Code) s
  let afterChoice := runDecoded (renameCode n.val chooseCode) afterSigma1
  let afterSigma0 := runDecoded (renameCode n.val sigma0Code) afterChoice
  have one := sigma1_frame n s
  have two := choose_frame n afterSigma1
  have three := sigma0_frame n afterChoice
  have four := majority_frame n afterSigma0
  exact ((one.append two).append three).append four

theorem groupRound_frame (n : Fin 8) (s : Arm64.State)
    (k : s.mem.canRead (s.readReg64 .x3) 8 = true)
    (w : s.mem.canRead (s.readReg64 .x4) 8 = true) :
    RoundFrame s (runDecoded (groupRound n.val) s) 88 8#64 := by
  have shape : groupRound n.val = renameCode n.val wordsCode ++ renameCode n.val arithmeticCode := by
    simp [groupRound, firstRound, renameCode, arithmeticCode, List.append_assoc]
  rw [shape, run_append]
  exact (words_frame n s k w).append (arithmetic_frame n _)

end Crypto.SHA512Block.ARM64
