import Proofs.Ed25519ScalarReduce.RISCVPrelude

namespace Crypto.Ed25519.ScalarReduce.RISCV64

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

open Crypto.RISCV64 (CPU Addr Instruction Reg)
open Crypto.Poly1305.RISCV64
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside read64_eq_of_cells)

def snapshots (n : Nat) : List Op := (List.range n).flatMap copyWord
def sourceAddress (s : CPU) (i : Nat) : Addr := s.reg 10 + BitVec.ofNat 64 (8 * i)
def copied (s : CPU) := execute (snapshots 8) (captured s)

private theorem copy_word_effect (i : Nat) (s : CPU) :
    let out := execute (copyWord i) s
    out.regs = (s.put 5 (s.mem.read64 (sourceAddress s i))).regs ∧
      out.pc = s.pc + 6#64 ∧
      out.mem = s.mem.write64 (s.reg 2 + BitVec.ofNat 64 (8 * i)) (s.mem.read64 (sourceAddress s i)) := by
  simp (config := {decide := true}) [copyWord, sourceAddress, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, CPU.reg,
    CPU.advance, CPU.put, CPU.write, Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store, BitVec.add_assoc]

private theorem copy_keeps (i : Nat) (s : CPU) (r : Reg) (other : r ≠ 5) :
    (execute (copyWord i) s).reg r = s.reg r := by
  unfold CPU.reg
  rw [(copy_word_effect i s).1]
  change (s.put 5 (s.mem.read64 (sourceAddress s i))).reg r = s.reg r
  rw [Crypto.RISCV64.reg_put, if_neg other]
  split
  · rename_i zero
    rw [zero, Crypto.RISCV64.reg_zero]
  · rfl

theorem snapshots_append (n : Nat) : snapshots (n + 1) = snapshots n ++ copyWord n := by
  simp [snapshots, List.range_succ, List.flatMap_append]

private theorem execute_append (a b : List Op) (s : CPU) :
    execute (a ++ b) s = execute b (execute a s) := by
  simp [execute, List.foldl_append]

theorem snapshots_keeps (n : Nat) (s : CPU) (r : Reg) (other : r ≠ 5) :
    (execute (snapshots n) s).reg r = s.reg r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [snapshots_append, execute_append, copy_keeps _ _ r other]
    exact ih

theorem snapshots_cursor (n : Nat) (s : CPU) :
    (execute (snapshots n) s).pc = s.pc + BitVec.ofNat 64 (6 * n) := by
  induction n with
  | zero => simp [snapshots, execute]
  | succ n ih =>
    rw [snapshots_append, execute_append, (copy_word_effect n _).2.1, ih, Nat.mul_succ,
      BitVec.ofNat_add, BitVec.add_assoc]

private theorem cells_after_copies (n : Nat) (s : CPU)
    (separated : ∀ (i : Nat), i < n → ∀ j : Fin 8,
      8 * i ≤ ((sourceAddress s i + BitVec.ofNat 64 j.val) - s.reg 2).toNat) :
    (execute (snapshots n) s).mem = writeWords s.mem (s.reg 2) (fun i => s.mem.read64 (sourceAddress s i)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let m := execute (snapshots n) s
    have old : m.mem = writeWords s.mem (s.reg 2) (fun i => s.mem.read64 (sourceAddress s i)) n :=
      ih (fun i h j => separated i (by omega) j)
    have copiedValue : m.mem.read64 (sourceAddress s n) = s.mem.read64 (sourceAddress s n) := by
      apply read64_eq_of_cells
      intro j
      rw [old]
      exact writeWords_outside _ _ _ _ _ (separated n (by omega) j)
    rw [snapshots_append, execute_append, (copy_word_effect n m).2.2]
    have stack : m.reg 2 = s.reg 2 := snapshots_keeps n s 2 (by decide)
    have input : m.reg 10 = s.reg 10 := snapshots_keeps n s 10 (by decide)
    have unchanged : sourceAddress m n = sourceAddress s n := by rw [sourceAddress, input]; rfl
    rw [stack, unchanged, copiedValue, old, writeWords]

theorem snapshots_memory (s : CPU)
    (separated : ∀ (i : Fin 8) (j : Fin 8),
      64 ≤ ((sourceAddress s i.val + BitVec.ofNat 64 j.val) - s.reg 2).toNat) :
    (execute (snapshots 8) s).mem = writeWords s.mem (s.reg 2) (fun i => s.mem.read64 (sourceAddress s i)) 8 :=
  cells_after_copies 8 s (fun i h j => (by omega : 8 * i ≤ 64).trans (separated ⟨i, h⟩ j))

theorem capture_and_copy (s : CPU) : execute setup s = copied s := by
  rw [setup_shape, execute_append, execute_append]
  rfl

end Crypto.Ed25519.ScalarReduce.RISCV64
