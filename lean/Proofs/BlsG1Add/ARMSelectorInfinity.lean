import Proofs.BlsG1Add.ARMSelectorPredicates

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace Crypto.BlsG1Add.ARM64

open Arm64 (State Reg Instr)
open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpSub.ARM64 (Reads)
open Crypto.Poly1305.ARM64 (addImm checkStraightLine)

def sourceRegister (second : Bool) : Reg := if second then .x1 else .x0

private theorem infinity_scan (s : State) (second : Bool)
    (read : Reads s.mem (s.readReg64 (sourceRegister second) + 96#64)) :
    (runDecoded (infinityScan (sourceRegister second)) s).readReg64 .x9 =
      (readWords s.mem (s.readReg64 (sourceRegister second) + 96#64)).orReduce := by
  have r₀ := read 0
  have r₁ := read 1
  have r₂ := read 2
  have r₃ := read 3
  have r₄ := read 4
  have r₅ := read 5
  cases second <;>
    simp (config := {decide := true}) [sourceRegister, State.readReg64, Arm64.RegFile.read, BitVec.add_assoc]
      at r₀ r₁ r₂ r₃ r₄ r₅ <;>
    simp (config := {decide := true}) [infinityScan, sourceRegister, BlsG1Double.ARM64.testPair,
      addImm, runDecoded, Words.orReduce, readWords, Arm64.execInstWithSvc, Arm64.execAddSubImm,
      Arm64.evalAddSub, Arm64.execMoveWide, Arm64.execLdp, Arm64.execLogicalShift,
      Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.evalAddrMode, Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, State.readReg, State.readReg64, State.writeReg,
      State.writeReg64, State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write,
      Arm64.Memory.readSized, BitVec.add_assoc, BitVec.or_assoc, addWithCarry64_add,
      r₀, r₁, r₂, r₃, r₄, r₅]

theorem infinity_result (s : State) (second : Bool) (dst : BitVec 5) (writable : dst ≠ 31#5)
    (read : Reads s.mem (s.readReg64 (sourceRegister second) + 96#64)) :
    (runDecoded (infinityCheck (sourceRegister second) (.gpr dst)) s).readReg64 (.gpr dst) =
      boolWord ((readWords s.mem (s.readReg64 (sourceRegister second) + 96#64)).value == 0) := by
  rw [infinityCheck, Crypto.Poly1305.ARM64.run_append, zero_register _ _ _ writable,
    infinity_scan s second read]
  exact congrArg boolWord (zero_reduce _)

def poolLoad : List Instr :=
  [.adr false .x11 (-4000#64), addImm .x11 .x11 56#12, addImm .x12 .x3 0#12]

def materializePair : List Instr :=
  [loadPair .x9 .x10 .x11,
   .stp .W64 .x9 .x10 (.Offset .x12 0#64),
   .stp .W64 .x9 .x10 (.Offset .x12 48#64),
   .stp .W64 .xzr .xzr (.Offset .x12 96#64),
   addImm .x12 .x12 16#12]

def materialize : List Instr := (List.replicate 3 materializePair).flatten

def loopSetup : List Instr :=
  [addImm .x9 .x3 576#12, addImm .x10 .x3 288#12, addImm .x11 .x3 0#12,
   .moveWide .W64 .MOVZ .x12 9#16 0]

theorem pool_site : checkStraightLine selectProgram 296 poolLoad = true := by decide +kernel

theorem materialize_site : checkStraightLine selectProgram 308 materialize = true := by decide +kernel

theorem loop_setup_site : checkStraightLine selectProgram 368 loopSetup = true := by decide +kernel

def poolAddress (s : State) : Word := s.pc - 3944#64

private theorem add_register (s : State) (i j : BitVec 5) (imm : BitVec 12) :
    Crypto.ChaCha20.ARM64.execute (addImm (.gpr i) (.gpr j) imm) s =
      (s.writeReg64 (.gpr i) (s.readReg64 (.gpr j)+imm.zeroExtend 64)).advancePC := by
  simp [Crypto.ChaCha20.ARM64.execute, addImm, Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.evalAddSub, State.readReg, State.writeReg, addWithCarry64_add]

private theorem adr_register (s : State) :
    Crypto.ChaCha20.ARM64.execute (.adr false .x11 (-4000#64)) s =
      (s.writeReg64 .x11 (s.pc + (-4000#64))).advancePC := rfl

private def registerSet (s : State) (r : BitVec 5) (w : Word) : State :=
  (s.writeReg64 (.gpr r) w).advancePC

private theorem registerSet_read (s : State) (r j : BitVec 5) (w : Word) (readable : j ≠ 31#5) :
    (registerSet s r w).readReg64 (.gpr j) = if j = r then w else s.readReg64 (.gpr j) := by
  simp [registerSet, State.readReg64, State.writeReg64, State.advancePC, Arm64.RegFile.read,
    Arm64.RegFile.write, readable]
  by_cases same : j = r <;> by_cases discarded : r = 31#5 <;> simp_all

private def poolState (s : State) : State :=
  let t := registerSet s 11#5 (s.pc + (-4000#64))
  let u := registerSet t 11#5 (t.readReg64 .x11 + (56#12).zeroExtend 64)
  registerSet u 12#5 (u.readReg64 .x3 + (0#12).zeroExtend 64)

private theorem pool_state (s : State) : runDecoded poolLoad s = poolState s := by
  change Crypto.ChaCha20.ARM64.execute (addImm .x12 .x3 0#12)
    (Crypto.ChaCha20.ARM64.execute (addImm .x11 .x11 56#12)
      (Crypto.ChaCha20.ARM64.execute (.adr false .x11 (-4000#64)) s)) = _
  rw [adr_register, add_register, add_register]
  rfl

private theorem pool_pointer (s : State) : (poolState s).readReg64 .x11 = poolAddress s := by
  unfold poolState
  simp only [Arm64.Reg.x11, registerSet_read _ _ _ _ (by decide : (11#5 : BitVec 5) ≠ 31#5),
    show (11#5 : BitVec 5) ≠ 12#5 by decide, if_false, if_true]
  simp only [poolAddress, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [show (-4000#64) + (56#12).zeroExtend 64 = -3944#64 by decide +kernel]

private theorem destination_pointer (s : State) : (poolState s).readReg64 .x12 = s.readReg64 .x3 := by
  unfold poolState
  simp only [Arm64.Reg.x12, Arm64.Reg.x3, registerSet_read _ _ _ _ (by decide : (12#5 : BitVec 5) ≠ 31#5),
    registerSet_read _ _ _ _ (by decide : (3#5 : BitVec 5) ≠ 31#5), if_true,
    show (3#5 : BitVec 5) ≠ 11#5 by decide, if_false,
    show (0#12).zeroExtend 64 = 0#64 by rfl, BitVec.add_zero]

theorem locate_pool (s : State) :
    (runDecoded poolLoad s).readReg64 .x11 = poolAddress s ∧
    (runDecoded poolLoad s).readReg64 .x12 = s.readReg64 .x3 ∧
    (runDecoded poolLoad s).mem = s.mem ∧
    (runDecoded poolLoad s).pc = s.pc + 12#64 ∧
    (runDecoded poolLoad s).status = s.status := by
  rw [pool_state]
  refine ⟨pool_pointer s, destination_pointer s, rfl, ?_, rfl⟩
  change s.pc + 4#64 + 4#64 + 4#64 = _
  rw [BitVec.add_assoc, BitVec.add_assoc]
  rfl

end Crypto.BlsG1Add.ARM64
