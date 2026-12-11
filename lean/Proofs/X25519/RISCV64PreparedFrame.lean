import Proofs.X25519.RISCV64PreparedCall

namespace Crypto.X25519.Ladder.RISCV64

open Crypto.RISCV64 (CPU Reg reg_put reg_advance)
open Crypto.X25519.Invert.RISCV64 (Op scalar)

private theorem keeps_addi (s : CPU) (r dst src : Reg) (n : BitVec 64) (away : r ≠ dst) :
    ((scalar (.addi dst src n) 2).step s).reg r = s.reg r := by
  change ((s.put dst (s.reg src + n)).advance 2).reg r = _
  rw [reg_advance, reg_put, if_neg away]
  split
  · next zero => subst r; rfl
  · rfl

private theorem keeps_mask (s : CPU) (r : Reg) (away : r ≠ 12) :
    (setupMask.step s).reg r = s.reg r := by
  change ((s.put 12 (s.reg 0 + s.reg 9)).advance 2).reg r = _
  rw [reg_advance, reg_put, if_neg away]
  split
  · next zero => subst r; rfl
  · rfl

private theorem keeps_address (s : CPU) (r : Reg) (i : Nat) (slot : Slot)
    (away : r ≠ BitVec.ofNat 5 (10 + i)) :
    ((loadAddress i slot).step s).reg r = s.reg r :=
  keeps_addi s r _ 2 _ away

theorem prepared_keeps (s : CPU) (i : Fin 24) (r : Reg)
    (away : r ≠ 10 ∧ r ≠ 11 ∧ r ≠ 12) :
    (prepared (argumentsAt i) s).reg r = s.reg r := by
  have shape := arguments_shape i
  generalize argumentsAt i = plan at shape ⊢
  cases shape with
  | @two routine first second =>
    cases routine <;> first
    | change ((loadAddress 1 second).step ((loadAddress 0 first).step s)).reg r = _
      rw [keeps_address _ r 1 _ away.2.1, keeps_address _ r 0 _ away.1]
    | change ((loadAddress 0 first).step ((loadAddress 1 second).step s)).reg r = _
      rw [keeps_address _ r 0 _ away.1, keeps_address _ r 1 _ away.2.1]
  | swap first second =>
    change (setupMask.step ((loadAddress 1 second).step ((loadAddress 0 first).step s))).reg r = _
    rw [keeps_mask _ r away.2.2, keeps_address _ r 1 _ away.2.1, keeps_address _ r 0 _ away.1]
  | three first second third =>
    change ((loadAddress 2 third).step ((loadAddress 1 second).step ((loadAddress 0 first).step s))).reg r = _
    rw [keeps_address _ r 2 _ away.2.2, keeps_address _ r 1 _ away.2.1, keeps_address _ r 0 _ away.1]

theorem call_keeps (s : CPU) (i : Fin 24) (r : Reg)
    (away : r ≠ 1 ∧ r ≠ 10 ∧ r ≠ 11 ∧ r ≠ 12) :
    (called i s).reg r = s.reg r :=
  (called_regs i s r away.1).trans (prepared_keeps s i r away.2)

end Crypto.X25519.Ladder.RISCV64
