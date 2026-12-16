import Proofs.BlsG2Mul.RISCVStandardCopyFrame

namespace Crypto.BlsG2Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.X25519.Invert.RISCV64 (execute)

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def copyPrefix (s : CPU) : Nat → CPU
  | 0 => s
  | n + 1 => execute roundCopy (copyPrefix s n)

private theorem counter_step (n : Fin 36) :
    BitVec.ofNat 64 (36 - n.val) - 1#64 = BitVec.ofNat 64 (36 - (n.val + 1)) := by
  revert n
  decide +kernel

private theorem branch_step (n : Fin 36) :
    (BitVec.ofNat 64 (36 - n.val) - 1#64 != 0#64) = decide (n.val + 1 < 36) := by
  revert n
  decide +kernel

structure CopyPrefixRegisters (s t : CPU) (n : Nat) : Prop where
  source : t.reg 29#5 = s.reg 29#5 + BitVec.ofNat 64 (8*n)
  dest : t.reg 30#5 = s.reg 30#5 + BitVec.ofNat 64 (8*n)
  count : t.reg 7#5 = BitVec.ofNat 64 (36-n)
  frame : ∀ r : Reg, r ≠ 28#5 → r ≠ 29#5 → r ≠ 30#5 → r ≠ 7#5 →
    t.reg r = s.reg r
  pc : t.pc = s.pc + (if n < 36 then 0#64 else 18#64)

theorem copy_prefix_registers (s : CPU) (count : s.reg 7#5 = 36#64)
    (n : Nat) (bound : n ≤ 36) : CopyPrefixRegisters s (copyPrefix s n) n := by
  induction n with
  | zero => exact ⟨by simp [copyPrefix], by simp [copyPrefix], by simpa [copyPrefix] using count,
      fun _ _ _ _ _ => rfl, by simp [copyPrefix]⟩
  | succ n ih =>
    let m := copyPrefix s n
    let i : Fin 36 := ⟨n, by omega⟩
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
      exact counter_step i
    · intro r a b c d
      exact (copy_frame m r a b c d).trans (p.frame r a b c d)
    · change (execute roundCopy m).pc = _
      rw [copy_pc, p.count, branch_step i, p.pc]
      have before : n < 36 := by omega
      simp only [if_pos before, BitVec.add_zero]
      by_cases more : n + 1 < 36 <;> simp [i, more] <;> omega

#print axioms copy_prefix_registers
end Crypto.BlsG2Mul.Standard.RISCV64
