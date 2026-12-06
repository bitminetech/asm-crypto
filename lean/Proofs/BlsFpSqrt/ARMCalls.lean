import Proofs.BlsFpSqrt.ARMInvocation
import Proofs.Poly1305.ARM64Replay

namespace Crypto.BlsFpSqrt.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (call_state)
open Crypto.HMACSHA256.ARM64 (frameMem enteredState)

def powerCall : Instr := .bl (BitVec.ofInt 64 (arm64PowDelta - 48))
def squareCall : Instr := .bl (BitVec.ofInt 64 (arm64MulDelta - 64))

def poweredEntry (s : State) : State := execute powerCall (prepared s)

structure PowerEntry (s out : State) (base : Address) : Prop where
  pc : out.pc = powAt base
  link : out.readReg64 .lr = base + 52#64
  stack : out.sp = candidateAt s
  output : out.readReg64 .x0 = candidateAt s
  input : out.readReg64 .x1 = (inputArea s).base
  exponent : out.readReg64 .x2 = exponentAt base
  destination : out.readReg64 .x19 = (outputArea s).base
  retainedInput : out.readReg64 .x20 = (inputArea s).base
  memory : out.mem = frameMem s 96#64
  live : out.status = s.status

private theorem power_pc {base : Address} (s : State) (pc : s.pc = base) :
    (poweredEntry s).pc = powAt base := by
  rw [poweredEntry, powerCall, call_state]
  simp (config := {decide := true}) only [prepared, enteredState, reg_write_gpr, reg_write_sp,
    reg_set_pc, reg_set_mem, pc_set_pc, mem_set_pc, mem_write_gpr, mem_write_sp, sp_set_pc, sp_write_gpr,
    sp_write_sp, status_set_pc, status_write_reg64, inputArea, outputArea,
    pc, powAt, BitVec.add_assoc]
  all_goals try rfl

private theorem power_link {base : Address} (s : State) (pc : s.pc = base) :
    (poweredEntry s).readReg64 .lr = base + 52#64 := by
  rw [poweredEntry, powerCall, call_state]
  simp (config := {decide := true}) only [prepared, enteredState, reg_write_gpr, reg_write_sp,
    reg_set_pc, reg_set_mem, pc_set_pc, mem_set_pc, mem_write_gpr, mem_write_sp, sp_set_pc, sp_write_gpr,
    sp_write_sp, status_set_pc, status_write_reg64, inputArea, outputArea,
    pc, powAt, BitVec.add_assoc]
  all_goals try rfl

private theorem power_stack {base : Address} (s : State) (pc : s.pc = base) :
    (poweredEntry s).sp = candidateAt s := by
  rw [poweredEntry, powerCall, call_state]
  simp (config := {decide := true}) only [prepared, enteredState, reg_write_gpr, reg_write_sp,
    reg_set_pc, reg_set_mem, pc_set_pc, mem_set_pc, mem_write_gpr, mem_write_sp, sp_set_pc, sp_write_gpr,
    sp_write_sp, status_set_pc, status_write_reg64, inputArea, outputArea,
    pc, powAt, BitVec.add_assoc]
  all_goals try rfl

private theorem power_output {base : Address} (s : State) (pc : s.pc = base) :
    (poweredEntry s).readReg64 .x0 = candidateAt s := by
  rw [poweredEntry, powerCall, call_state]
  simp (config := {decide := true}) only [prepared, enteredState, reg_write_gpr, reg_write_sp,
    reg_set_pc, reg_set_mem, pc_set_pc, mem_set_pc, mem_write_gpr, mem_write_sp, sp_set_pc, sp_write_gpr,
    sp_write_sp, status_set_pc, status_write_reg64, inputArea, outputArea,
    pc, powAt, BitVec.add_assoc]
  all_goals try rfl

private theorem power_input {base : Address} (s : State) (pc : s.pc = base) :
    (poweredEntry s).readReg64 .x1 = (inputArea s).base := by
  rw [poweredEntry, powerCall, call_state]
  simp (config := {decide := true}) only [prepared, enteredState, reg_write_gpr, reg_write_sp,
    reg_set_pc, reg_set_mem, pc_set_pc, mem_set_pc, mem_write_gpr, mem_write_sp, sp_set_pc, sp_write_gpr,
    sp_write_sp, status_set_pc, status_write_reg64, inputArea, outputArea,
    pc, powAt, BitVec.add_assoc]
  all_goals try rfl

private theorem power_exponent {base : Address} (s : State) (pc : s.pc = base) :
    (poweredEntry s).readReg64 .x2 = exponentAt base := by
  rw [poweredEntry, powerCall, call_state]
  simp (config := {decide := true}) only [prepared, enteredState, reg_write_gpr, reg_write_sp,
    reg_set_pc, reg_set_mem, pc_set_pc, mem_set_pc, mem_write_gpr, mem_write_sp, sp_set_pc, sp_write_gpr,
    sp_write_sp, status_set_pc, status_write_reg64, inputArea, outputArea,
    pc, powAt, BitVec.add_assoc]
  all_goals try rfl

private theorem power_destination {base : Address} (s : State) (pc : s.pc = base) :
    (poweredEntry s).readReg64 .x19 = (outputArea s).base := by
  rw [poweredEntry, powerCall, call_state]
  simp (config := {decide := true}) only [prepared, enteredState, reg_write_gpr, reg_write_sp,
    reg_set_pc, reg_set_mem, pc_set_pc, mem_set_pc, mem_write_gpr, mem_write_sp, sp_set_pc, sp_write_gpr,
    sp_write_sp, status_set_pc, status_write_reg64, inputArea, outputArea,
    pc, powAt, BitVec.add_assoc]
  all_goals try rfl

private theorem power_retainedInput {base : Address} (s : State) (pc : s.pc = base) :
    (poweredEntry s).readReg64 .x20 = (inputArea s).base := by
  rw [poweredEntry, powerCall, call_state]
  simp (config := {decide := true}) only [prepared, enteredState, reg_write_gpr, reg_write_sp,
    reg_set_pc, reg_set_mem, pc_set_pc, mem_set_pc, mem_write_gpr, mem_write_sp, sp_set_pc, sp_write_gpr,
    sp_write_sp, status_set_pc, status_write_reg64, inputArea, outputArea,
    pc, powAt, BitVec.add_assoc]
  all_goals try rfl

private theorem power_memory {base : Address} (s : State) (pc : s.pc = base) :
    (poweredEntry s).mem = frameMem s 96#64 := by
  rw [poweredEntry, powerCall, call_state]
  simp (config := {decide := true}) only [prepared, enteredState, reg_write_gpr, reg_write_sp,
    reg_set_pc, reg_set_mem, pc_set_pc, mem_set_pc, mem_write_gpr, mem_write_sp, sp_set_pc, sp_write_gpr,
    sp_write_sp, status_set_pc, status_write_reg64, inputArea, outputArea,
    pc, powAt, BitVec.add_assoc]
  all_goals try rfl

private theorem power_live {base : Address} (s : State) (pc : s.pc = base) :
    (poweredEntry s).status = s.status := by
  rw [poweredEntry, powerCall, call_state]
  simp (config := {decide := true}) only [prepared, enteredState, reg_write_gpr, reg_write_sp,
    reg_set_pc, reg_set_mem, pc_set_pc, mem_set_pc, mem_write_gpr, mem_write_sp, sp_set_pc, sp_write_gpr,
    sp_write_sp, status_set_pc, status_write_reg64, inputArea, outputArea,
    pc, powAt, BitVec.add_assoc]
  all_goals try rfl

theorem power_entry {base : Address} (s : State) (pc : s.pc = base) :
    PowerEntry s (poweredEntry s) base :=
  ⟨power_pc s pc, power_link s pc, power_stack s pc,
   power_output s pc, power_input s pc, power_exponent s pc,
   power_destination s pc, power_retainedInput s pc, power_memory s pc,
   power_live s pc⟩

def squareSetup : List Instr :=
  [.addSubImm .W64 .ADD .x0 .sp 48 false,
   .addSubImm .W64 .ADD .x1 .sp 0 false,
   .addSubImm .W64 .ADD .x2 .sp 0 false]

theorem square_shape : squareArguments = squareSetup := by decide +kernel

def squareEntry (s : State) : State := execute squareCall (runDecoded squareSetup s)

structure SquareEntry (s out : State) (base : Address) : Prop where
  pc : out.pc = mulAt base
  link : out.readReg64 .lr = base + 68#64
  stack : out.sp = s.sp
  output : out.readReg64 .x0 = s.sp + 48#64
  left : out.readReg64 .x1 = s.sp
  right : out.readReg64 .x2 = s.sp
  destination : out.readReg64 .x19 = s.readReg64 .x19
  retainedInput : out.readReg64 .x20 = s.readReg64 .x20
  memory : out.mem = s.mem
  live : out.status = s.status

private theorem square_pc {base : Address} (s : State) (pc : s.pc = base + 52#64) :
    (squareEntry s).pc = mulAt base := by
  rw [squareEntry, squareCall, call_state]
  simp (config := {decide := true}) [squareSetup, runDecoded, execInstWithSvc,
    execAddSubImm, evalAddSub, addWithCarry64_add, State.readReg, State.writeReg,
    State.readReg64, State.writeReg64, State.setPC, State.advancePC, RegFile.read, RegFile.write,
    pc, mulAt, BitVec.add_assoc]

private theorem square_link {base : Address} (s : State) (pc : s.pc = base + 52#64) :
    (squareEntry s).readReg64 .lr = base + 68#64 := by
  rw [squareEntry, squareCall, call_state]
  simp (config := {decide := true}) [squareSetup, runDecoded, execInstWithSvc,
    execAddSubImm, evalAddSub, addWithCarry64_add, State.readReg, State.writeReg,
    State.readReg64, State.writeReg64, State.setPC, State.advancePC, RegFile.read, RegFile.write,
    pc, mulAt, BitVec.add_assoc]

private theorem square_stack {base : Address} (s : State) (pc : s.pc = base + 52#64) :
    (squareEntry s).sp = s.sp := by
  rw [squareEntry, squareCall, call_state]
  simp (config := {decide := true}) [squareSetup, runDecoded, execInstWithSvc,
    execAddSubImm, evalAddSub, addWithCarry64_add, State.readReg, State.writeReg,
    State.readReg64, State.writeReg64, State.setPC, State.advancePC, RegFile.read, RegFile.write,
    pc, mulAt, BitVec.add_assoc]

private theorem square_output {base : Address} (s : State) (pc : s.pc = base + 52#64) :
    (squareEntry s).readReg64 .x0 = s.sp + 48#64 := by
  rw [squareEntry, squareCall, call_state]
  simp (config := {decide := true}) [squareSetup, runDecoded, execInstWithSvc,
    execAddSubImm, evalAddSub, addWithCarry64_add, State.readReg, State.writeReg,
    State.readReg64, State.writeReg64, State.setPC, State.advancePC, RegFile.read, RegFile.write,
    pc, mulAt, BitVec.add_assoc]

private theorem square_left {base : Address} (s : State) (pc : s.pc = base + 52#64) :
    (squareEntry s).readReg64 .x1 = s.sp := by
  rw [squareEntry, squareCall, call_state]
  simp (config := {decide := true}) [squareSetup, runDecoded, execInstWithSvc,
    execAddSubImm, evalAddSub, addWithCarry64_add, State.readReg, State.writeReg,
    State.readReg64, State.writeReg64, State.setPC, State.advancePC, RegFile.read, RegFile.write,
    pc, mulAt, BitVec.add_assoc]

private theorem square_right {base : Address} (s : State) (pc : s.pc = base + 52#64) :
    (squareEntry s).readReg64 .x2 = s.sp := by
  rw [squareEntry, squareCall, call_state]
  simp (config := {decide := true}) [squareSetup, runDecoded, execInstWithSvc,
    execAddSubImm, evalAddSub, addWithCarry64_add, State.readReg, State.writeReg,
    State.readReg64, State.writeReg64, State.setPC, State.advancePC, RegFile.read, RegFile.write,
    pc, mulAt, BitVec.add_assoc]

private theorem square_destination {base : Address} (s : State) (pc : s.pc = base + 52#64) :
    (squareEntry s).readReg64 .x19 = s.readReg64 .x19 := by
  rw [squareEntry, squareCall, call_state]
  simp (config := {decide := true}) [squareSetup, runDecoded, execInstWithSvc,
    execAddSubImm, evalAddSub, addWithCarry64_add, State.readReg, State.writeReg,
    State.readReg64, State.writeReg64, State.setPC, State.advancePC, RegFile.read, RegFile.write,
    pc, mulAt, BitVec.add_assoc]

private theorem square_retainedInput {base : Address} (s : State) (pc : s.pc = base + 52#64) :
    (squareEntry s).readReg64 .x20 = s.readReg64 .x20 := by
  rw [squareEntry, squareCall, call_state]
  simp (config := {decide := true}) [squareSetup, runDecoded, execInstWithSvc,
    execAddSubImm, evalAddSub, addWithCarry64_add, State.readReg, State.writeReg,
    State.readReg64, State.writeReg64, State.setPC, State.advancePC, RegFile.read, RegFile.write,
    pc, mulAt, BitVec.add_assoc]

private theorem square_memory {base : Address} (s : State) (pc : s.pc = base + 52#64) :
    (squareEntry s).mem = s.mem := by
  rw [squareEntry, squareCall, call_state]
  simp (config := {decide := true}) [squareSetup, runDecoded, execInstWithSvc,
    execAddSubImm, evalAddSub, addWithCarry64_add, State.readReg, State.writeReg,
    State.readReg64, State.writeReg64, State.setPC, State.advancePC, RegFile.read, RegFile.write,
    pc, mulAt, BitVec.add_assoc]

private theorem square_live {base : Address} (s : State) (pc : s.pc = base + 52#64) :
    (squareEntry s).status = s.status := by
  rw [squareEntry, squareCall, call_state]
  simp (config := {decide := true}) [squareSetup, runDecoded, execInstWithSvc,
    execAddSubImm, evalAddSub, addWithCarry64_add, State.readReg, State.writeReg,
    State.readReg64, State.writeReg64, State.setPC, State.advancePC, RegFile.read, RegFile.write,
    pc, mulAt, BitVec.add_assoc]

theorem square_entry {base : Address} (s : State) (pc : s.pc = base + 52#64) :
    SquareEntry s (squareEntry s) base :=
  ⟨square_pc s pc, square_link s pc, square_stack s pc,
   square_output s pc, square_left s pc, square_right s pc,
   square_destination s pc, square_retainedInput s pc, square_memory s pc,
   square_live s pc⟩

end Crypto.BlsFpSqrt.ARM64
