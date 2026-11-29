import Proofs.HKDFSHA256.RISCV64ExpandBlockCode

namespace Crypto.HKDFSHA256.RISCV64

open Crypto.RISCV64
open scoped Crypto.HMACSHA256.RISCV64
open Crypto.HMACSHA256.RISCV64 (routineAddress decodeRange runOps runOpsEvents ProgramExecution
  RoutineGrant RangeReady linked_ready_range_executes localBodies routine_readonly_of_exec)

private abbrev Op := Crypto.HMACSHA256.RISCV64.Op

set_option maxRecDepth 8192
set_option maxHeartbeats 4700000

def amountCode : List Op := [
  .sub 6 21 24, .scalar ⟨.addi 5 0 32, 4⟩, .scalar ⟨.branch .ltu 6 5 6, 4⟩]
def capAmountCode : List Op := [.scalar ⟨.add 6 0 5, 2⟩]
def outputAddressesCode : List Op := [
  .scalar ⟨.addi 30 2 64, 4⟩, .scalar ⟨.add 29 25 24, 4⟩]
def stepCode : List Op := [
  .scalar ⟨.addi 24 24 32, 4⟩, .scalar ⟨.addi 22 22 1, 2⟩,
  .scalar ⟨.jump (-246#64), 2⟩]
def successCode : List Op := [.scalar ⟨.addi 10 0 0, 2⟩]

theorem amount_decoded : decodeRange expand 0x182 3 = some amountCode := by decide +kernel
theorem cap_decoded : decodeRange expand 0x18e 1 = some capAmountCode := by decide +kernel
theorem output_addresses_decoded : decodeRange expand 0x190 2 = some outputAddressesCode := by decide +kernel
theorem step_decoded : decodeRange expand 0x1c2 3 = some stepCode := by decide +kernel
theorem success_decoded : decodeRange expand 0x1ca 1 = some successCode := by decide +kernel

def amountState (s : CPU) : CPU :=
  let n := s.reg 21#5 - s.reg 24#5
  ((s.put 6 n).put 5 32).advance (if n.toNat < 32 then 14 else 12)
def capAmount (s : CPU) : CPU := (s.put 6 (s.reg 5#5)).advance 2
def outputAddresses (s : CPU) : CPU :=
  ((s.put 30 (s.reg 2#5 + 64#64)).put 29 (s.reg 25#5 + s.reg 24#5)).advance 8
def stepState (s : CPU) : CPU :=
  { (s.put 24 (s.reg 24#5 + 32#64)).put 22 (s.reg 22#5 + 1#64) with pc := s.pc - 240#64 }
def successState (s : CPU) : CPU := (s.put 10 0).advance 2

theorem amount_effect (s : CPU) : runOps amountCode s = amountState s := by
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  simp (config := {decide := true}) only [amountCode, amountState, runOps, List.foldl_cons, List.foldl_nil,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Branch.taken, BitVec.ult,
    reg_advance, reg_put, if_true, if_false, zero, BitVec.zero_add]
  simp only [CPU.put, CPU.advance, BitVec.add_assoc, zero, BitVec.zero_add]
  have z : (0 : Addr) + 32 = 32 := by decide
  rw [z]
  simp only [decide_eq_true_eq]
  have constant : (32 : Addr).toNat = 32 := rfl
  rw [constant]
  by_cases small : (s.reg 21#5 - s.reg 24#5).toNat < 32
  · simp only [if_pos (show (s.reg 21 - s.reg 24).toNat < 32 from small), if_pos small]
    rfl
  · simp only [if_neg (show ¬ (s.reg 21 - s.reg 24).toNat < 32 from small), if_neg small]
    rfl

theorem cap_effect (s : CPU) : runOps capAmountCode s = capAmount s := by
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  simp only [capAmountCode, capAmount, runOps, List.foldl_cons, List.foldl_nil,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, zero, BitVec.zero_add, CPU.advance, CPU.put]
  rw [show s.reg 0 = (0 : Addr) from zero, show (0 : Addr) + s.reg 5 = s.reg 5 from BitVec.zero_add _]
  rfl

theorem output_addresses_effect (s : CPU) : runOps outputAddressesCode s = outputAddresses s := by
  simp (config := {decide := true}) only [outputAddressesCode, outputAddresses, runOps,
    List.foldl_cons, List.foldl_nil, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    reg_advance, reg_put, if_false, if_true]
  simp [CPU.put, CPU.advance, BitVec.add_assoc]

theorem step_effect (s : CPU) : runOps stepCode s = stepState s := by
  simp (config := {decide := true}) only [stepCode, stepState, runOps, List.foldl_cons, List.foldl_nil,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, reg_advance, reg_put, if_false, if_true]
  simp [CPU.put, CPU.advance, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem success_effect (s : CPU) : runOps successCode s = successState s := by
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  simp [successCode, successState, runOps, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    zero, CPU.advance, CPU.put]

private theorem fetched {base off s ops} (grant : RoutineGrant base expand s.mem)
    (ready : RangeReady expand base s.mem off s ops) :
    ProgramExecution base s (runOpsEvents ops s) (runOps ops s) :=
  linked_ready_range_executes expand base off s ops (by simp [localBodies]) grant.loaded
    (routine_readonly_of_exec grant.executable) ready

theorem amount_fetched (base : Addr) (s : CPU) (pc : s.pc = routineAddress base expand + 0x182#64)
    (code : RoutineGrant base expand s.mem) :
    ProgramExecution base s (runOpsEvents amountCode s) (amountState s) := by
  have aligned := code.aligned
  have exec := code.executable
  have ready : RangeReady expand base s.mem 0x182 s amountCode := by
    unfold amountCode
    hmac_range_permissions pc aligned exec pc pc pc pc
  rw [← amount_effect]
  exact fetched code ready

theorem cap_amount_fetched (base : Addr) (s : CPU) (pc : s.pc = routineAddress base expand + 0x18e#64)
    (code : RoutineGrant base expand s.mem) :
    ProgramExecution base s (runOpsEvents capAmountCode s) (capAmount s) := by
  have aligned := code.aligned
  have exec := code.executable
  have ready : RangeReady expand base s.mem 0x18e s capAmountCode := by
    unfold capAmountCode
    hmac_range_permissions pc aligned exec pc pc pc pc
  rw [← cap_effect]
  exact fetched code ready

theorem output_addresses_fetched (base : Addr) (s : CPU) (pc : s.pc = routineAddress base expand + 0x190#64)
    (code : RoutineGrant base expand s.mem) :
    ProgramExecution base s (runOpsEvents outputAddressesCode s) (outputAddresses s) := by
  have aligned := code.aligned
  have exec := code.executable
  have ready : RangeReady expand base s.mem 0x190 s outputAddressesCode := by
    unfold outputAddressesCode
    hmac_range_permissions pc aligned exec pc pc pc pc
  rw [← output_addresses_effect]
  exact fetched code ready

theorem step_fetched (base : Addr) (s : CPU) (pc : s.pc = routineAddress base expand + 0x1c2#64)
    (code : RoutineGrant base expand s.mem) :
    ProgramExecution base s (runOpsEvents stepCode s) (stepState s) := by
  have aligned := code.aligned
  have exec := code.executable
  have ready : RangeReady expand base s.mem 0x1c2 s stepCode := by
    unfold stepCode
    hmac_range_permissions pc aligned exec pc pc pc pc
  rw [← step_effect]
  exact fetched code ready

theorem success_fetched (base : Addr) (s : CPU) (pc : s.pc = routineAddress base expand + 0x1ca#64)
    (code : RoutineGrant base expand s.mem) :
    ProgramExecution base s (runOpsEvents successCode s) (successState s) := by
  have aligned := code.aligned
  have exec := code.executable
  have ready : RangeReady expand base s.mem 0x1ca s successCode := by
    unfold successCode
    hmac_range_permissions pc aligned exec pc pc pc pc
  rw [← success_effect]
  exact fetched code ready

end Crypto.HKDFSHA256.RISCV64
