import Proofs.BlsG1Neg.RISCV64CopyWord
import Proofs.BlsG1Neg.CopyMemory

namespace Crypto.BlsG1Neg.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add.RISCV64 (execute_append)

def copyIterations : Nat → List Op
  | 0 => []
  | n + 1 => copyWord ++ copyIterations n

structure CopyOutcome (n : Nat) (s t : CPU) : Prop where
  memory : t.mem = copiedMemory n s.mem (s.reg 29#5) (s.reg 30#5)
  pc : t.pc = s.pc + if n = 0 then 0#64 else 18#64
  source : t.reg 29#5 = s.reg 29#5 + BitVec.ofNat 64 (8 * n)
  target : t.reg 30#5 = s.reg 30#5 + BitVec.ofNat 64 (8 * n)
  counter : t.reg 7#5 = 0#64

theorem copy_iterations (n : Nat) (s : CPU) (fits : n < 2 ^ 64)
    (length : s.reg 7#5 = BitVec.ofNat 64 n) :
    CopyOutcome n s (execute (copyIterations n) s) := by
  induction n generalizing s with
  | zero =>
    refine ⟨rfl, (BitVec.add_zero _).symm, ?_, ?_, length⟩
    · exact (BitVec.add_zero _).symm
    · exact (BitVec.add_zero _).symm
  | succ n ih =>
    let step := execute copyWord s
    obtain ⟨memory, source, dest, counter, pc⟩ := copy_word_effect s
    have remaining : step.reg 7#5 = BitVec.ofNat 64 n := by
      rw [counter, length, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have next := ih step (by omega) remaining
    have branch : s.reg 7#5 = 1#64 ↔ n = 0 := by
      rw [length]
      constructor
      · intro h
        have same := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits] at same
        omega
      · rintro rfl
        rfl
    rw [copyIterations, execute_append]
    refine ⟨?_, ?_, ?_, ?_, next.counter⟩
    · rw [next.memory, memory, source, dest]
      rfl
    · rw [next.pc, pc]
      by_cases last : n = 0
      · rw [if_pos ((branch).mpr last), if_pos last, if_neg (Nat.succ_ne_zero n), BitVec.add_zero]
      · rw [if_neg (mt branch.mp last), if_neg last, if_neg (Nat.succ_ne_zero n)]
    · rw [next.source, source, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (8#64)]
    · rw [next.target, dest, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (8#64)]

end Crypto.BlsG1Neg.RISCV64
