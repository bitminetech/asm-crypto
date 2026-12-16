import Proofs.BlsG2Mul.RISCVStandardSelectFrame

namespace Crypto.BlsG2Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.X25519.Invert.RISCV64 (execute)

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def selectPrefix (s : CPU) : Nat → CPU
  | 0 => s
  | n + 1 => execute selectRound (selectPrefix s n)

private theorem counter_step (n : Fin 36) :
    BitVec.ofNat 64 (36 - n.val) - 1#64 = BitVec.ofNat 64 (36 - (n.val + 1)) := by
  revert n
  decide +kernel

private theorem branch_step (n : Fin 36) :
    (BitVec.ofNat 64 (36 - n.val) - 1#64 != 0#64) = decide (n.val + 1 < 36) := by
  revert n
  decide +kernel

structure PrefixRegisters (s t : CPU) (n : Nat) : Prop where
  dest : t.reg 28#5 = s.reg 28#5 + BitVec.ofNat 64 (8*n)
  source : t.reg 29#5 = s.reg 29#5 + BitVec.ofNat 64 (8*n)
  count : t.reg 30#5 = BitVec.ofNat 64 (36-n)
  mask : t.reg 5#5 = s.reg 5#5
  frame : ∀ r : Reg, r ≠ 6#5 → r ≠ 7#5 → r ≠ 28#5 → r ≠ 29#5 → r ≠ 30#5 →
    t.reg r = s.reg r
  pc : t.pc = s.pc + (if n < 36 then 0#64 else 34#64)

theorem prefix_registers (s : CPU) (count : s.reg 30#5 = 36#64)
    (n : Nat) (bound : n ≤ 36) : PrefixRegisters s (selectPrefix s n) n := by
  induction n with
  | zero => exact ⟨by simp [selectPrefix], by simp [selectPrefix], by simpa [selectPrefix] using count,
      rfl, fun _ _ _ _ _ _ => rfl, by simp [selectPrefix]⟩
  | succ n ih =>
    let m := selectPrefix s n
    let i : Fin 36 := ⟨n, by omega⟩
    have p := ih (by omega)
    have q := round_pointers m
    refine ⟨?_, ?_, ?_, q.2.2.2.trans p.mask, ?_, ?_⟩
    · change (execute selectRound m).reg 28#5 = _
      rw [q.1, p.dest, BitVec.add_assoc, ← BitVec.ofNat_add]
      simp only [Nat.mul_succ]
    · change (execute selectRound m).reg 29#5 = _
      rw [q.2.1, p.source, BitVec.add_assoc, ← BitVec.ofNat_add]
      simp only [Nat.mul_succ]
    · change (execute selectRound m).reg 30#5 = _
      rw [q.2.2.1, p.count]
      exact counter_step i
    · intro r a b c d e
      exact (round_frame m r a b c d e).trans (p.frame r a b c d e)
    · change (execute selectRound m).pc = _
      rw [round_pc, p.count, branch_step i, p.pc]
      have before : n < 36 := by omega
      simp only [if_pos before, BitVec.add_zero]
      by_cases more : n + 1 < 36 <;> simp [i, more] <;> omega

#print axioms prefix_registers
end Crypto.BlsG2Mul.Standard.RISCV64
