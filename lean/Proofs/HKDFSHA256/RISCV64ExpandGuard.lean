import Proofs.HKDFSHA256.RISCV64ExpandFrame
import Proofs.HKDFSHA256.ExpandContract
import Proofs.HMACSHA256.Capacity

namespace Crypto.HKDFSHA256.RISCV64

open Crypto.RISCV64 Crypto.Reference
open scoped Crypto.HMACSHA256.RISCV64
open Crypto.HMACSHA256.RISCV64
  (decodeRange routineAddress runOps runOpsEvents ProgramExecution RoutineGrant
   RangeReady linked_ready_range_executes routine_readonly_of_exec localBodies)

private abbrev Op := Crypto.HMACSHA256.RISCV64.Op

set_option maxRecDepth 8192
set_option maxHeartbeats 3800000

def lengthCode : List Op := [
  .scalar ⟨.add 9 0 10, 2⟩, .scalar ⟨.add 18 0 11, 2⟩,
  .scalar ⟨.add 19 0 13, 2⟩, .scalar ⟨.add 20 0 14, 2⟩,
  .scalar ⟨.load .double 21 12 0, 4⟩, .scalar ⟨.addi 10 0 2, 2⟩,
  .scalar ⟨.addi 5 0 8192, 2⟩, .scalar ⟨.addi 5 5 (-32#64), 2⟩,
  .scalar ⟨.branch .ltu 5 21 414, 4⟩]

def scratchCode : List Op := [
  .scalar ⟨.addi 10 0 1, 2⟩,
  .scalar ⟨.load .double 23 18 16, 4⟩,
  .scalar ⟨.load .double 5 19 0, 4⟩,
  .scalar ⟨.addi 6 0 129, 4⟩,
  .scalar ⟨.branch .ltu 5 6 396, 4⟩]

def scratchCheck : List Op :=
  [.sub 5 5 6, .scalar ⟨.branch .ltu 5 23 388, 4⟩]

def outputCode : List Op := [
  .scalar ⟨.load .double 5 20 0, 4⟩, .scalar ⟨.addi 6 0 24, 2⟩,
  .scalar ⟨.branch .ltu 5 6 378, 4⟩]

def outputCheck : List Op :=
  [.sub 5 5 6, .scalar ⟨.branch .ltu 5 21 370, 4⟩]

private theorem decodedLength : decodeRange expand 0x1c 9 = some lengthCode := by decide +kernel
private theorem decodedScratch : decodeRange expand 0x32 5 = some scratchCode := by decide +kernel
private theorem decodedScratchCheck : decodeRange expand 0x44 2 = some scratchCheck := by decide +kernel
private theorem decodedOutput : decodeRange expand 0x4c 3 = some outputCode := by decide +kernel
private theorem decodedOutputCheck : decodeRange expand 0x56 2 = some outputCheck := by decide +kernel

def lengthState (s : CPU) : CPU :=
  let length := s.mem.read64 (s.reg 12)
  let args := (((s.put 9 (s.reg 10)).put 18 (s.reg 11)).put 19 (s.reg 13)).put 20 (s.reg 14)
  let setup := ((args.put 21 length).put 10 2).put 5 8160
  setup.advance (if 8160 < length.toNat then 432 else 22)

def scratchState (s : CPU) : CPU :=
  let cap := s.mem.read64 (s.reg 19)
  let count := s.mem.read64 (s.reg 18 + 16)
  let setup := (((s.put 10 1).put 23 count).put 5 cap).put 6 129
  setup.advance (if cap.toNat < 129 then 410 else 18)

def outputState (s : CPU) : CPU :=
  let cap := s.mem.read64 (s.reg 20)
  ((s.put 5 cap).put 6 24).advance (if cap.toNat < 24 then 384 else 10)

def checkedState (s : CPU) (count : Reg) (reject : Nat) : CPU :=
  let room := s.reg 5 - s.reg 6
  (s.put 5 room).advance (if room.toNat < (s.reg count).toNat then reject else 8)

private theorem length_model (s : CPU) : runOps lengthCode s = lengthState s := by
  simp (config := {decide := true}) [lengthCode, runOps, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    lengthState, Width.load, Branch.taken, BitVec.ult, reg_zero, reg_put, reg_advance, memory_advance,
    memory_put, -BitVec.toNat_add]
  split <;> simp [CPU.put, CPU.advance, Vector.set_set, BitVec.add_assoc, show s.reg 0#5 = 0#64 from reg_zero s]

private theorem scratch_model (s : CPU) : runOps scratchCode s = scratchState s := by
  simp (config := {decide := true}) [scratchCode, runOps, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    scratchState, Width.load, Branch.taken, BitVec.ult, reg_zero, reg_put, reg_advance, memory_advance,
    memory_put, -BitVec.toNat_add]
  split <;> simp [CPU.put, CPU.advance, Vector.set_set, BitVec.add_assoc, show s.reg 0#5 = 0#64 from reg_zero s]

private theorem output_model (s : CPU) : runOps outputCode s = outputState s := by
  simp (config := {decide := true}) [outputCode, runOps, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    outputState, Width.load, Branch.taken, BitVec.ult, reg_zero, reg_put, reg_advance, memory_advance,
    memory_put, -BitVec.toNat_add]
  split <;> simp [CPU.put, CPU.advance, Vector.set_set, BitVec.add_assoc, show s.reg 0#5 = 0#64 from reg_zero s]

private theorem scratchCheck_model (s : CPU) : runOps scratchCheck s = checkedState s 23 392 := by
  simp (config := {decide := true}) [scratchCheck, runOps, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    checkedState, Branch.taken, BitVec.ult, reg_put, reg_advance, memory_advance, memory_put,
    -BitVec.toNat_sub]
  split <;> simp [CPU.put, CPU.advance, BitVec.add_assoc]

private theorem outputCheck_model (s : CPU) : runOps outputCheck s = checkedState s 21 374 := by
  simp (config := {decide := true}) [outputCheck, runOps, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    checkedState, Branch.taken, BitVec.ult, reg_put, reg_advance, memory_advance, memory_put,
    -BitVec.toNat_sub]
  split <;> simp [CPU.put, CPU.advance, BitVec.add_assoc]

theorem expand_length_fetched (base : Addr) (s : CPU)
    (pc : s.pc = routineAddress base expand + 0x1c#64) (code : RoutineGrant base expand s.mem)
    (rd : (Access.read (s.reg 12) .double).permitted s.mem = true) :
    ProgramExecution base s (runOpsEvents lengthCode s) (lengthState s) := by
  have aligned := code.aligned
  have exec := code.executable
  have readAt : (Access.read (s.reg 12 + 0#64) .double).permitted s.mem = true := by simpa using rd
  have ready : RangeReady expand base s.mem 0x1c s lengthCode := by
    unfold lengthCode
    hmac_range_permissions pc aligned exec rd rd rd rd
  rw [← length_model]
  exact linked_ready_range_executes expand base 0x1c s lengthCode (by simp [localBodies]) code.loaded
    (routine_readonly_of_exec exec) ready

theorem expand_scratch_fetched (base : Addr) (s : CPU)
    (pc : s.pc = routineAddress base expand + 0x32#64) (code : RoutineGrant base expand s.mem)
    (scratch : (Access.read (s.reg 19) .double).permitted s.mem = true)
    (info : (Access.read (s.reg 18 + 16#64) .double).permitted s.mem = true) :
    ProgramExecution base s (runOpsEvents scratchCode s) (scratchState s) := by
  have aligned := code.aligned
  have exec := code.executable
  have readAt : (Access.read (s.reg 19 + 0#64) .double).permitted s.mem = true := by simpa using scratch
  have ready : RangeReady expand base s.mem 0x32 s scratchCode := by
    unfold scratchCode
    hmac_range_permissions pc aligned exec scratch scratch info info
  rw [← scratch_model]
  exact linked_ready_range_executes expand base 0x32 s scratchCode (by simp [localBodies]) code.loaded
    (routine_readonly_of_exec exec) ready

theorem expand_scratch_count_fetched (base : Addr) (s : CPU)
    (pc : s.pc = routineAddress base expand + 0x44#64) (code : RoutineGrant base expand s.mem) :
    ProgramExecution base s (runOpsEvents scratchCheck s) (checkedState s 23 392) := by
  have aligned := code.aligned
  have exec := code.executable
  have ready : RangeReady expand base s.mem 0x44 s scratchCheck := by
    unfold scratchCheck
    hmac_range_permissions pc aligned exec pc pc pc pc
  rw [← scratchCheck_model]
  exact linked_ready_range_executes expand base 0x44 s scratchCheck (by simp [localBodies]) code.loaded
    (routine_readonly_of_exec exec) ready

theorem expand_output_fetched (base : Addr) (s : CPU)
    (pc : s.pc = routineAddress base expand + 0x4c#64) (code : RoutineGrant base expand s.mem)
    (rd : (Access.read (s.reg 20) .double).permitted s.mem = true) :
    ProgramExecution base s (runOpsEvents outputCode s) (outputState s) := by
  have aligned := code.aligned
  have exec := code.executable
  have readAt : (Access.read (s.reg 20 + 0#64) .double).permitted s.mem = true := by simpa using rd
  have ready : RangeReady expand base s.mem 0x4c s outputCode := by
    unfold outputCode
    hmac_range_permissions pc aligned exec rd rd rd rd
  rw [← output_model]
  exact linked_ready_range_executes expand base 0x4c s outputCode (by simp [localBodies]) code.loaded
    (routine_readonly_of_exec exec) ready

theorem expand_output_count_fetched (base : Addr) (s : CPU)
    (pc : s.pc = routineAddress base expand + 0x56#64) (code : RoutineGrant base expand s.mem) :
    ProgramExecution base s (runOpsEvents outputCheck s) (checkedState s 21 374) := by
  have aligned := code.aligned
  have exec := code.executable
  have ready : RangeReady expand base s.mem 0x56 s outputCheck := by
    unfold outputCheck
    hmac_range_permissions pc aligned exec pc pc pc pc
  rw [← outputCheck_model]
  exact linked_ready_range_executes expand base 0x56 s outputCheck (by simp [localBodies]) code.loaded
    (routine_readonly_of_exec exec) ready

end Crypto.HKDFSHA256.RISCV64
