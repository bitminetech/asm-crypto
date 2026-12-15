import Proofs.BlsG1Mul.RISCVStandardCopyLoop

namespace Crypto.BlsAggregateKeys.RISCV64
open Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.X25519.Invert.RISCV64 (execute)

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def limbs (point : Bool) : Nat := if point then 18 else 6

private theorem counter_step (point : Bool) (n : Fin (limbs point)) :
    BitVec.ofNat 64 (limbs point - n.val) - 1#64 = BitVec.ofNat 64 (limbs point - (n.val + 1)) := by
  revert n
  cases point <;> decide +kernel

private theorem branch_step (point : Bool) (n : Fin (limbs point)) :
    (BitVec.ofNat 64 (limbs point - n.val) - 1#64 != 0#64) = decide (n.val + 1 < limbs point) := by
  revert n
  cases point <;> decide +kernel

structure CopyPrefixRegisters (point : Bool) (s t : CPU) (n : Nat) : Prop where
  source : t.reg 29#5 = s.reg 29#5 + BitVec.ofNat 64 (8*n)
  dest : t.reg 30#5 = s.reg 30#5 + BitVec.ofNat 64 (8*n)
  count : t.reg 7#5 = BitVec.ofNat 64 (limbs point-n)
  frame : ∀ r : Reg, r ≠ 28#5 → r ≠ 29#5 → r ≠ 30#5 → r ≠ 7#5 →
    t.reg r = s.reg r
  pc : t.pc = s.pc + (if n < limbs point then 0#64 else 18#64)

theorem copy_prefix_registers (point : Bool) (s : CPU) (count : s.reg 7#5 = BitVec.ofNat 64 (limbs point))
    (n : Nat) (bound : n ≤ limbs point) : CopyPrefixRegisters point s (copyPrefix s n) n := by
  induction n with
  | zero => exact ⟨by simp [copyPrefix], by simp [copyPrefix], by simpa [copyPrefix] using count,
      fun _ _ _ _ _ => rfl, by cases point <;> simp [copyPrefix, limbs]⟩
  | succ n ih =>
    let m := copyPrefix s n
    let i : Fin (limbs point) := ⟨n, by omega⟩
    have p := ih (by omega)
    have q := copy_pointers m
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change (execute roundCopy m).reg 29#5 = _
      rw [q.1, p.source, BitVec.add_assoc, ← BitVec.ofNat_add]
      simp only [Nat.mul_succ]
    · change (execute roundCopy m).reg 30#5 = _
      rw [q.2.1, p.dest, BitVec.add_assoc, ← BitVec.ofNat_add]
      simp only [Nat.mul_succ]
    · change (execute roundCopy m).reg 7#5 = _
      rw [q.2.2, p.count]
      exact counter_step point i
    · intro r a b c d
      exact (copy_frame m r a b c d).trans (p.frame r a b c d)
    · change (execute roundCopy m).pc = _
      rw [copy_pc, p.count, branch_step point i, p.pc]
      have before : n < limbs point := by omega
      simp only [if_pos before, BitVec.add_zero]
      by_cases more : n + 1 < limbs point <;> simp [i, more] <;> omega

#print axioms copy_prefix_registers
end Crypto.BlsAggregateKeys.RISCV64
