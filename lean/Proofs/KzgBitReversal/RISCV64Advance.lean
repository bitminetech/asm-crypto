import Proofs.KzgBitReversal.RISCV64Effects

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

open Crypto.X25519.Add.RISCV64 (scalar)

private def increment : Op := scalar (.addi 14 14 1) 2
private def repeatBranch : Op := scalar (.branch .ltu 14 11 (-72#64)) 4

private theorem increment_step (s : CPU) :
    increment.step s = (s.advance 2).put 14#5 (s.reg 14#5 + 1#64) := rfl

private theorem branch_step (s : CPU) :
    repeatBranch.step s = if (s.reg 14#5).ult (s.reg 11#5) then
      ⟨s.pc + (-72#64), s.regs, s.mem⟩ else s.advance 4 := rfl

private theorem advance_step (s : CPU) :
    execute advance s = repeatBranch.step (increment.step s) := rfl

attribute [local irreducible] execute

private def advancedIndex (s : CPU) : CPU := (s.advance 2).put 14#5 (s.reg 14#5 + 1#64)

private theorem advanced_when (s : CPU) :
    execute advance s = if (s.reg 14#5 + 1#64).ult (s.reg 11#5)
      then ⟨s.pc + (2#64 + (-72#64)), (advancedIndex s).regs, s.mem⟩
      else ⟨s.pc + 6#64, (advancedIndex s).regs, s.mem⟩ := by
  rw [advance_step, branch_step, increment_step]
  have test : (((s.advance 2).put 14#5 (s.reg 14#5 + 1#64)).reg 14#5).ult
      (((s.advance 2).put 14#5 (s.reg 14#5 + 1#64)).reg 11#5) =
      (s.reg 14#5 + 1#64).ult (s.reg 11#5) := by simp (config := {decide := true})
  rw [test]
  have back : s.pc + 2#64 + (-72#64) = s.pc + (2#64 + (-72#64)) := BitVec.add_assoc ..
  have forward : s.pc + 2#64 + 4#64 = s.pc + 6#64 := (BitVec.add_assoc ..).trans rfl
  change (if _ then CPU.mk (s.pc + 2#64 + (-72#64)) (advancedIndex s).regs s.mem
    else CPU.mk (s.pc + 2#64 + 4#64) (advancedIndex s).regs s.mem) = _
  rw [back, forward]

private theorem kept_pc (s : CPU) :
    (execute advance s).pc = (if (s.reg 14#5 + 1#64).ult (s.reg 11#5)
      then s.pc + (2#64 + (-72#64)) else s.pc + 6#64) := by
  rw [advanced_when]
  split <;> rfl

private theorem kept_regs_mem (s : CPU) :
    (execute advance s).regs = (advancedIndex s).regs ∧ (execute advance s).mem = s.mem := by
  rw [advanced_when]
  split <;> exact ⟨rfl, rfl⟩

theorem advance_effect (s : CPU) :
    let out := execute advance s
    out.reg 14#5 = s.reg 14#5 + 1#64 ∧ out.pc =
      (if (s.reg 14#5 + 1#64).ult (s.reg 11#5) then s.pc + (2#64 + (-72#64)) else s.pc + 6#64) ∧
      out.mem = s.mem := by
  obtain ⟨regs, memory⟩ := kept_regs_mem s
  refine ⟨?_, kept_pc s, memory⟩
  have same : (execute advance s).reg 14#5 = (advancedIndex s).reg 14#5 := by
    simp only [Crypto.RISCV64.CPU.reg, regs]
  rw [same]
  simp [advancedIndex]

end Crypto.KzgBitReversal.RISCV64
