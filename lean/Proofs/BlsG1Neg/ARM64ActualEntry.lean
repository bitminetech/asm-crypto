import Proofs.BlsG1Neg.ARM64ActualStage
import Proofs.Poly1305.ARM64CallerFrame

namespace Crypto.BlsG1Neg.ARM64Actual
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (callerEnter enter_caller reserveLocals run_append)
open Crypto.HMACSHA256.ARM64 (savedRegister writeWords)

private def frameMemory (s : Arm64.State) (width : BitVec 64) : Arm64.Memory :=
  writeWords s.mem (s.sp - width) (fun i => s.readReg64 (savedRegister i)) 6

def frameMem (s : Arm64.State) : Arm64.Memory :=
  writeWords s.mem (s.sp - 48#64) (fun i => s.readReg64 (savedRegister i)) 6

private def enteredFrame (s : Arm64.State) (width : BitVec 64) : Arm64.State :=
  let stack := s.sp - width
  let saved := (s.setMem (frameMemory s width)).writeReg64 .sp stack
  (saved.writeReg64 .x29 stack).setPC (s.pc + 16#64)

def entered (s : Arm64.State) : Arm64.State :=
  let stack := s.sp - 48#64
  let saved := (s.setMem (frameMem s)).writeReg64 .sp stack
  (saved.writeReg64 .x29 stack).setPC (s.pc + 16#64)

private theorem aligned_setMem (s : Arm64.State) (m : Arm64.Memory) :
    (s.setMem m).spAligned = s.spAligned := rfl

private theorem aligned_stack (s : Arm64.State) (sp : BitVec 64) :
    (s.writeReg64 .sp sp).spAligned = ((sp &&& 15#64) == 0#64) := rfl

structure Captured (initial state : Arm64.State) : Prop where
  src : state.readReg64 .x19 = initial.readReg64 .x0
  dst : state.readReg64 .x20 = initial.readReg64 .x1
  stack : state.sp = initial.sp - 96#64
  memory : state.mem = frameMem initial
  pc : state.pc = initial.pc + 28#64
  live : state.status = initial.status

def captured (s : Arm64.State) := runDecoded entry s

set_option maxRecDepth 64000 in
set_option maxHeartbeats 2500000 in
private theorem enter_frame (s : Arm64.State) (width : BitVec 64)
    (aligned : s.spAligned = true) (frameAligned : (s.sp - width) &&& 15#64 = 0#64)
    (canWrite : ∀ i : Fin 6, s.mem.canWrite (s.sp - width + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    runDecoded ((Crypto.HMACSHA256.ARM64.saveCode width).take 4) s = enteredFrame s width := by
  have w0 : s.mem.canWrite (s.sp - width) 8 = true := by simpa using canWrite ⟨0, by decide⟩
  have w1 : s.mem.canWrite (s.sp - width + 8#64) 8 = true := canWrite ⟨1, by decide⟩
  have w2 : s.mem.canWrite (s.sp - width + 16#64) 8 = true := canWrite ⟨2, by decide⟩
  have w3 : s.mem.canWrite (s.sp - width + 24#64) 8 = true := canWrite ⟨3, by decide⟩
  have w4 : s.mem.canWrite (s.sp - width + 32#64) 8 = true := canWrite ⟨4, by decide⟩
  have w5 : s.mem.canWrite (s.sp - width + 40#64) 8 = true := canWrite ⟨5, by decide⟩
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc] at frameAligned w0 w1 w2 w3 w4 w5
  simp (config := { decide := true, maxDischargeDepth := 64 }) [Crypto.HMACSHA256.ARM64.saveCode, runDecoded,
    Arm64.execInstWithSvc, Arm64.execStp, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.MemWidth.bytes, Arm64.Memory.writeSized,
    aligned, frameAligned, aligned_stack, aligned_setMem, BitVec.add_assoc, BitVec.sub_eq_add_neg,
    addWithCarry64_add, Arm64.Reg.x29, Arm64.Reg.lr, Arm64.Reg.x19, Arm64.Reg.x20,
    Arm64.Reg.x21, Arm64.Reg.x22, Arm64.Reg.x23, Arm64.Reg.x24, Arm64.Reg.x25, Arm64.Reg.x26,
    Arm64.Reg.x27, Arm64.Reg.x28, enteredFrame, frameMemory, writeWords, savedRegister,
    w0, w1, w2, w3, w4, w5]
  simp (config := { decide := true }) [Arm64.State.setPC, Arm64.State.advancePC,
    Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.State.setMem, Arm64.RegFile.write,
    Arm64.RegFile.read, BitVec.add_assoc, BitVec.sub_eq_add_neg, Arm64.State.spAligned, frameAligned,
    w0, w1, w2, w3, w4, w5]


theorem enter_code (s : Arm64.State)
    (aligned : s.spAligned = true) (frameAligned : (s.sp - 48#64) &&& 15#64 = 0#64)
    (canWrite : ∀ i : Fin 6, s.mem.canWrite (s.sp - 48#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    runDecoded saves s = entered s :=
  enter_frame s 48#64 aligned frameAligned canWrite


set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem capture_effect (s : Arm64.State) (aligned : s.spAligned = true)
    (frameAligned : (s.sp - 48#64) &&& 15#64 = 0#64)
    (writable : ∀ i : Fin 6, s.mem.canWrite (s.sp - 48#64 + BitVec.ofNat 64 (8*i.val)) 8 = true) :
    Captured s (captured s) := by
  unfold captured entry
  rw [run_append, enter_code s aligned frameAligned writable]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [entered, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm,
      Arm64.evalAddSub, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
      Arm64.State.setMem, Arm64.State.setPC, Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write,
      BitVec.add_assoc, BitVec.sub_sub, addWithCarry64_sub]
  change (Arm64.AddWithCarry64 (s.sp - 48#64) (~~~48#64) true).1 = _
  rw [addWithCarry64_sub, BitVec.sub_sub]
  rfl

theorem args_effect (s : Arm64.State) :
    runDecoded args s = (s.writeReg64 .x0 s.sp |>.writeReg64 .x1 (s.readReg64 .x20 + 48#64) |>.setPC (s.pc + 8#64)) := by
  simp (config := {decide := true}) [args, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64,
    Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setPC, Arm64.RegFile.read,
    Arm64.RegFile.write, addWithCarry64_add, BitVec.add_assoc]

#print axioms capture_effect
#print axioms args_effect
end Crypto.BlsG1Neg.ARM64Actual
