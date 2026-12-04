import Proofs.KzgBitReversal.RISCV64Code
import Proofs.KzgBitReversal.ReverseLoop
import Proofs.X25519Add.RISCV64Frames

namespace Crypto.KzgBitReversal.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add.RISCV64 (execute_append)

@[local simp] private theorem zero_register (s : CPU) : s.reg 0#5 = 0#64 :=
  Crypto.RISCV64.reg_zero s

@[local simp] private theorem register_projection (s : CPU) (pc : Addr) (mem : Arm64.Memory)
    (r : BitVec 5) : (CPU.mk pc s.regs mem).reg r = s.reg r := rfl

@[local simp] private theorem register_after_put (s : CPU) (pc : Addr) (mem : Arm64.Memory)
    (w r : BitVec 5) (value : Addr) :
    (CPU.mk pc (s.put w value).regs mem).reg r = (s.put w value).reg r := rfl

def exchanged (m : Arm64.Memory) (a b : Addr) : Arm64.Memory :=
  (m.write64 a (m.read64 b)).write64 b (m.read64 a)

def exchangeData : List Op := exchange.take 4
def exchangePointers : List Op := (exchange.drop 4).take 3
def exchangeTest : List Op := exchange.drop 7

theorem exchange_partition : exchange = exchangeData ++ exchangePointers ++ exchangeTest := rfl

set_option maxRecDepth 8192 in
theorem data_effect (s : CPU) :
    let out := execute exchangeData s
    out.mem = exchanged s.mem (s.reg 15#5) (s.reg 16#5) ∧
      out.reg 15#5 = s.reg 15#5 ∧ out.reg 16#5 = s.reg 16#5 ∧
      out.reg 28#5 = s.reg 28#5 ∧ out.pc = s.pc + 16 := by
  simp (config := {decide := true}) [exchange, exchangeData, exchanged, execute, Op.step,
    Crypto.X25519.Add.RISCV64.scalar, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store,
    BitVec.add_assoc]

theorem pointers_effect (s : CPU) :
    let out := execute exchangePointers s
    out.mem = s.mem ∧ out.reg 15#5 = s.reg 15#5 + 8 ∧ out.reg 16#5 = s.reg 16#5 + 8 ∧
      out.reg 28#5 = s.reg 28#5 - 8 ∧ out.pc = s.pc + 6 := by
  simp (config := {decide := true}) [exchange, exchangePointers, execute, Op.step,
    Crypto.X25519.Add.RISCV64.scalar, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, BitVec.add_assoc, BitVec.sub_eq_add_neg]

private theorem test_step (s : CPU) :
    execute exchangeTest s =
      (if s.reg 28#5 = 0#64 then s.advance 4 else ⟨s.pc + (-22#64), s.regs, s.mem⟩) := by
  change (if (s.reg 28#5 != s.reg 0#5) then
    ⟨s.pc + (-22#64), s.regs, s.mem⟩ else s.advance 4) = _
  rw [zero_register]
  by_cases zero : s.reg 28#5 = 0#64
  · simp [zero]
  · simp [zero]

attribute [local irreducible] execute exchange exchangeData exchangePointers exchangeTest

private theorem branch_pc (s : CPU) :
    (execute exchangeTest s).pc =
      (if s.reg 28#5 = 0#64 then s.pc + 4#64 else s.pc + (-22#64)) := by
  rw [test_step]
  by_cases zero : s.reg 28#5 = 0#64
  · simp only [zero, if_true]
    rfl
  · simp only [zero, if_false]

private theorem branch_frame (s : CPU) :
    (execute exchangeTest s).regs = s.regs ∧ (execute exchangeTest s).mem = s.mem := by
  rw [test_step]
  split <;> exact ⟨rfl, rfl⟩

theorem test_effect (s : CPU) :
    let out := execute exchangeTest s
    out.mem = s.mem ∧ out.reg 15#5 = s.reg 15#5 ∧ out.reg 16#5 = s.reg 16#5 ∧
      out.reg 28#5 = s.reg 28#5 ∧ out.pc = (if s.reg 28#5 = 0#64 then s.pc + 4#64 else s.pc + (-22#64)) := by
  obtain ⟨regs, mem⟩ := branch_frame s
  have reg (r : BitVec 5) : (execute exchangeTest s).reg r = s.reg r := by
    simp only [Crypto.RISCV64.CPU.reg, regs]
  exact ⟨mem, reg _, reg _, reg _, branch_pc s⟩

theorem exchange_effect (s : CPU) :
    let out := execute exchange s
    out.mem = exchanged s.mem (s.reg 15#5) (s.reg 16#5) ∧
      out.reg 15#5 = s.reg 15#5 + 8 ∧ out.reg 16#5 = s.reg 16#5 + 8 ∧
      out.reg 28#5 = s.reg 28#5 - 8 ∧ out.pc = (if s.reg 28#5 = 8 then s.pc + 26 else s.pc) := by
  have seq : execute exchange s =
      execute exchangeTest (execute exchangePointers (execute exchangeData s)) := by
    calc
      execute exchange s = execute (exchangeData ++ exchangePointers ++ exchangeTest) s :=
        congrArg (fun ops => execute ops s) exchange_partition
      _ = execute exchangeTest (execute (exchangeData ++ exchangePointers) s) :=
        execute_append _ _ _
      _ = _ := congrArg (execute exchangeTest) (execute_append _ _ _)
  rw [seq]
  obtain ⟨memory, left, right, remaining, pc⟩ := data_effect s
  obtain ⟨memory', left', right', remaining', pc'⟩ := pointers_effect (execute exchangeData s)
  obtain ⟨memory'', left'', right'', remaining'', pc''⟩ :=
    test_effect (execute exchangePointers (execute exchangeData s))
  refine ⟨memory''.trans (memory'.trans memory), ?_, ?_, ?_, ?_⟩
  · rw [left'', left', left]
  · rw [right'', right', right]
  · rw [remaining'', remaining', remaining]
  · rw [pc'', remaining', remaining, pc', pc]
    have done : s.reg 28#5 - 8#64 = 0#64 ↔ s.reg 28#5 = 8#64 := by
      rw [BitVec.sub_eq_iff_eq_add, BitVec.zero_add]
    simp [done, BitVec.add_assoc]

end Crypto.KzgBitReversal.RISCV64
