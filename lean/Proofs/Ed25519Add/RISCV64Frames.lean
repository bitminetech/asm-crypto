import Proofs.Ed25519Add.RISCV64Program

namespace Crypto.Ed25519.Add.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (Op execute)

theorem execute_append (front back : List Op) (s : CPU) :
    execute (front ++ back) s = execute back (execute front s) := by
  simp [execute, List.foldl_append]

def frame (before after : CPU) (touched : List Reg) : Prop :=
  after.mem = before.mem ∧ ∀ r : Reg, r ∉ touched → after.reg r = before.reg r

set_option maxRecDepth 8192 in
theorem sumWord_frame (s : CPU) (d : Reg) (off : Addr) :
    frame s (execute (sumWord d off) s) [d, 5, 7, 29] := by
  refine ⟨?_, ?_⟩
  · simp [sumWord, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step]
  · intro r outside
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
    change r ≠ d ∧ r ≠ 5#5 ∧ r ≠ 7#5 ∧ r ≠ 29#5 at outside
    by_cases zero : r = 0#5
    · subst r
      exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · simp [sumWord, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, zero,
        outside.1, outside.2.1, outside.2.2.1, outside.2.2.2]

set_option maxRecDepth 8192 in
theorem foldWord_frame (s : CPU) (d : Reg) :
    frame s (execute (foldWord d) s) [d, 29] := by
  refine ⟨?_, ?_⟩
  · simp [foldWord, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step]
  · intro r outside
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
    change r ≠ d ∧ r ≠ 29#5 at outside
    by_cases zero : r = 0#5
    · subst r
      exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · simp [foldWord, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, zero,
        outside.1, outside.2]

set_option maxRecDepth 8192 in
theorem mask_frame (s : CPU) : frame s (execute mask s) [29] := by
  refine ⟨?_, ?_⟩
  · simp [mask, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step]
  · intro r outside
    simp only [List.mem_singleton] at outside
    change r ≠ 29#5 at outside
    by_cases zero : r = 0#5
    · subst r
      exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · simp [mask, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, zero, outside]

end Crypto.Ed25519.Add.RISCV64
