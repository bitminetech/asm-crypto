import Proofs.BlsG1Mul.RISCVStandardCopyLoop

namespace Crypto.BlsSkToPk.RISCV64
open Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.X25519.Invert.RISCV64 (execute)

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def limbs (xy : Bool) : Nat := if xy then 12 else 6

private theorem counter_step (xy : Bool) (n : Fin (limbs xy)) :
    BitVec.ofNat 64 (limbs xy - n.val) - 1#64 = BitVec.ofNat 64 (limbs xy - (n.val + 1)) := by
  revert n
  cases xy <;> decide +kernel

private theorem branch_step (xy : Bool) (n : Fin (limbs xy)) :
    (BitVec.ofNat 64 (limbs xy - n.val) - 1#64 != 0#64) = decide (n.val + 1 < limbs xy) := by
  revert n
  cases xy <;> decide +kernel

structure CopyPrefixRegisters (xy : Bool) (s t : CPU) (n : Nat) : Prop where
  source : t.reg 29#5 = s.reg 29#5 + BitVec.ofNat 64 (8*n)
  dest : t.reg 30#5 = s.reg 30#5 + BitVec.ofNat 64 (8*n)
  count : t.reg 7#5 = BitVec.ofNat 64 (limbs xy-n)
  frame : ∀ r : Reg, r ≠ 28#5 → r ≠ 29#5 → r ≠ 30#5 → r ≠ 7#5 →
    t.reg r = s.reg r
  pc : t.pc = s.pc + (if n < limbs xy then 0#64 else 18#64)

theorem copy_prefix_registers (xy : Bool) (s : CPU) (count : s.reg 7#5 = BitVec.ofNat 64 (limbs xy))
    (n : Nat) (bound : n ≤ limbs xy) : CopyPrefixRegisters xy s (copyPrefix s n) n := by
  induction n with
  | zero => exact ⟨by simp [copyPrefix], by simp [copyPrefix], by simpa [copyPrefix] using count,
      fun _ _ _ _ _ => rfl, by cases xy <;> simp [copyPrefix, limbs]⟩
  | succ n ih =>
    let m := copyPrefix s n
    let i : Fin (limbs xy) := ⟨n, by omega⟩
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
      exact counter_step xy i
    · intro r a b c d
      exact (copy_frame m r a b c d).trans (p.frame r a b c d)
    · change (execute roundCopy m).pc = _
      rw [copy_pc, p.count, branch_step xy i, p.pc]
      have before : n < limbs xy := by omega
      simp only [if_pos before, BitVec.add_zero]
      by_cases more : n + 1 < limbs xy <;> simp [i, more] <;> omega

#print axioms copy_prefix_registers
end Crypto.BlsSkToPk.RISCV64
