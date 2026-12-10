import Proofs.Ed25519FeMul.RISCV64Program
import Proofs.X25519Mul.RISCV64Serial
import Proofs.Ed25519FeMul.ExactArithmetic

namespace Crypto.Ed25519.FeMul.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add.RISCV64 (scalar execute_append)
open Crypto.X25519.Mul.RISCV64 (move exit)

private theorem cpu_ext (s t : CPU) (pc : s.pc = t.pc) (regs : s.regs = t.regs) (mem : s.mem = t.mem) : s = t := by
  cases s; cases t; simp_all

private theorem reserve_permutation (s : CPU) :
    execute ([scalar (.addi 2 2 (-64)) 2] ++ argumentPermutation) s =
      execute (argumentPermutation ++ [scalar (.addi 2 2 (-64)) 2]) s := by
  apply cpu_ext <;> simp (config := {decide := true}) [argumentPermutation, move, scalar, execute, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put,
    Crypto.RISCV64.CPU.reg, Vector.getElem_set] <;> try (apply Vector.ext; intro i hi; interval_cases i <;> simp_all [Vector.getElem_set])

private theorem status_return (s : CPU) :
    execute ([scalar (.addi 10 0 0) 2] ++ exit) s = (execute exit s).put 10#5 0#64 := by
  have zero := Crypto.RISCV64.reg_zero s
  apply cpu_ext <;> simp (config := {decide := true}) [exit, scalar, execute, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put,
    Crypto.RISCV64.CPU.reg, Vector.getElem_set, zero] <;> try (apply Vector.ext; intro i hi; interval_cases i <;> simp_all [Vector.getElem_set])


def sharedBody : List Op := Crypto.X25519.Mul.RISCV64.entry.drop 1 ++
  Crypto.X25519.Mul.RISCV64.product ++ Crypto.X25519.Mul.RISCV64.scale ++
  Crypto.X25519.Mul.RISCV64.sumLow ++ Crypto.X25519.Mul.RISCV64.foldTop ++
  Crypto.X25519.Mul.RISCV64.foldLast ++ Crypto.X25519.Add.RISCV64.stores

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem composed_execution (s : CPU) :
    execute program s = (execute Crypto.X25519.Mul.RISCV64.program
      (execute argumentPermutation s)).put 10#5 0#64 := by
  have commute := reserve_permutation s
  simp only [execute_append] at commute
  have new_code : program = [scalar (.addi 2 2 (-64)) 2] ++ argumentPermutation ++
      sharedBody ++ [scalar (.addi 10 0 0) 2] ++ exit := by rfl
  have old_code : Crypto.X25519.Mul.RISCV64.program =
      [scalar (.addi 2 2 (-64)) 2] ++ sharedBody ++ exit := by rfl
  rw [new_code, old_code]
  simp only [List.append_assoc, execute_append]
  rw [commute]
  simpa only [execute_append] using
    status_return (execute sharedBody (execute [scalar (.addi 2 2 (-64)) 2] (execute argumentPermutation s)))


theorem permutation_facts (s : CPU) :
    let t := execute argumentPermutation s
    t.mem = s.mem ∧ t.reg 2#5 = s.reg 2#5 ∧ t.reg 1#5 = s.reg 1#5 ∧
      t.reg 10#5 = s.reg 12#5 ∧ t.reg 11#5 = s.reg 10#5 ∧ t.reg 12#5 = s.reg 11#5 := by
  have zero := Crypto.RISCV64.reg_zero s
  simp (config := {decide := true}) [argumentPermutation, move, scalar, execute, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step] <;> exact zero

end Crypto.Ed25519.FeMul.RISCV64
