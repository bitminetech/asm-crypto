import Proofs.HKDFSHA256.RISCV64ExpandFrame

namespace Crypto.HKDFSHA256.RISCV64

open Crypto.RISCV64
open scoped Crypto.HMACSHA256.RISCV64
open Crypto.HMACSHA256.RISCV64 (routineAddress runOps runOpsEvents RangeReady decodeRange ProgramExecution
  RoutineGrant routine_readonly_of_exec linked_ready_range_executes localBodies setPC setPC_reg setPC_mem)

set_option maxRecDepth 8192
set_option maxHeartbeats 4400000

private abbrev Op := Crypto.HMACSHA256.RISCV64.Op

def seedHeaderCode : List Op := [
  .scalar ⟨.addi 5 0 24, 2⟩, .scalar ⟨.store .double 5 20 8, 4⟩,
  .scalar ⟨.store .double 21 20 16, 4⟩, .scalar ⟨.load .double 5 19 0, 4⟩,
  .scalar ⟨.addi 5 5 (-8#64), 2⟩, .scalar ⟨.store .double 5 19 8, 4⟩]

def seedRegisterCode : List Op := [
  .scalar ⟨.addi 22 0 1, 2⟩, .scalar ⟨.addi 24 0 0, 2⟩, .scalar ⟨.addi 25 20 24, 4⟩,
  .lui 26 0xd8e000#64, .scalar ⟨.addi 26 26 (-0x727#64), 4⟩, .scalar ⟨.slli 26 26 13, 2⟩,
  .scalar ⟨.addi 26 26 (-0x4e5#64), 4⟩, .scalar ⟨.slli 26 26 13, 2⟩,
  .scalar ⟨.addi 26 26 0x363#64, 4⟩, .scalar ⟨.slli 26 26 12, 2⟩, .scalar ⟨.addi 26 26 0x636#64, 4⟩]

theorem seed_header_decoded : decodeRange expand 0x9c 6 = some seedHeaderCode := by
  decide +kernel

theorem seed_register_decoded : decodeRange expand 0xb0 11 = some seedRegisterCode := by
  decide +kernel

def seedOutput (s : CPU) : Arm64.Memory :=
  (s.mem.write64 (s.reg 20#5 + 8#64) 24#64).write64 (s.reg 20#5 + 16#64) (s.reg 21#5)

def seedHeaderState (s : CPU) : CPU :=
  let size := (seedOutput s).read64 (s.reg 19#5) - 8#64
  setPC ((s.put 5 size).write ((seedOutput s).write64 (s.reg 19#5 + 8#64) size)) (s.pc + 20#64)

def seedRegisterState (s : CPU) : CPU :=
  let counts := (s.put 22 1).put 24 0
  ((counts.put 25 (s.reg 20#5 + 24#64)).put 26 0x3636363636363636#64).advance 34

theorem seed_header_effect (s : CPU) : runOps seedHeaderCode s = seedHeaderState s := by
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  simp (config := {decide := true}) only [seedHeaderCode, runOps, List.foldl_cons, List.foldl_nil,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Width.load, Width.store,
    reg_zero, reg_put, reg_advance, reg_write, if_true, if_false, BitVec.zero_add]
  simp [seedHeaderState, seedOutput, CPU.advance, CPU.put, CPU.write, setPC, zero, Vector.set_set,
    BitVec.add_assoc, BitVec.sub_eq_add_neg]

theorem seed_register_effect (s : CPU) : runOps seedRegisterCode s = seedRegisterState s := by
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  simp (config := {decide := true}) only [seedRegisterCode, runOps, List.foldl_cons, List.foldl_nil,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    reg_put, reg_advance, if_true, if_false, zero, BitVec.zero_add]
  simp (config := {decide := true}) [seedRegisterState, CPU.advance, CPU.put, Vector.set_set, BitVec.add_assoc, zero]

theorem seed_header_fetched (base : Addr) (s : CPU) (pos : s.pc = routineAddress base expand + 0x9c#64)
    (code : RoutineGrant base expand s.mem)
    (read : (Access.read (s.reg 19#5) .double).permitted s.mem = true)
    (offsetWrite : (Access.write (s.reg 20#5 + 8#64) .double).permitted s.mem = true)
    (countWrite : (Access.write (s.reg 20#5 + 16#64) .double).permitted s.mem = true)
    (scratchWrite : (Access.write (s.reg 19#5 + 8#64) .double).permitted s.mem = true) :
    ProgramExecution base s (runOpsEvents seedHeaderCode s) (seedHeaderState s) := by
  have aligned := code.aligned
  have exec := code.executable
  have readZero : (Access.read (s.reg 19#5 + 0) .double).permitted s.mem = true := by
    change (Access.read (s.reg 19#5 + 0#64) .double).permitted s.mem = true
    simpa only [BitVec.add_zero] using read
  have ready : RangeReady expand base s.mem 0x9c s seedHeaderCode := by
    unfold seedHeaderCode
    hmac_range_permissions pos aligned exec readZero readZero offsetWrite countWrite
  rw [← seed_header_effect]
  exact linked_ready_range_executes expand base 0x9c s seedHeaderCode (by simp [localBodies]) code.loaded
    (routine_readonly_of_exec exec) ready

theorem seed_registers_fetched (base : Addr) (s : CPU) (pos : s.pc = routineAddress base expand + 0xb0#64)
    (code : RoutineGrant base expand s.mem) :
    ProgramExecution base s (runOpsEvents seedRegisterCode s) (seedRegisterState s) := by
  have aligned := code.aligned
  have exec := code.executable
  have ready : RangeReady expand base s.mem 0xb0 s seedRegisterCode := by
    unfold seedRegisterCode
    hmac_range_permissions pos aligned exec pos pos pos pos
  rw [← seed_register_effect]
  exact linked_ready_range_executes expand base 0xb0 s seedRegisterCode (by simp [localBodies]) code.loaded
    (routine_readonly_of_exec exec) ready

end Crypto.HKDFSHA256.RISCV64
