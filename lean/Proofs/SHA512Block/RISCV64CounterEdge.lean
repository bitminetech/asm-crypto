import Proofs.SHA512Block.RISCV64FirstRoundCode

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Instruction Branch)
open Crypto.Poly1305.RISCV64 (Op execute)

def countdownCode (counter : Reg) (offset : Addr) : List Op :=
  [scalar (.addi counter counter (-1#64)) 2, scalar (.branch .ne counter 0 offset) 4]

/-- The shared compressed decrement and full-width backward branch of the
RV64 SHA-512 byte, schedule, and round loops. -/
theorem countdown_effect (s : CPU) (counter : Reg) (offset : Addr)
    (nonzero : counter ≠ 0#5) (n : Nat) (fit : n < 2 ^ 64)
    (count : s.reg counter = BitVec.ofNat 64 (n + 1)) :
    let updated := (s.advance 2).put counter (BitVec.ofNat 64 n)
    execute (countdownCode counter offset) s =
      if n = 0 then updated.advance 4 else {updated with pc := updated.pc + offset} := by
  let updated := (s.advance 2).put counter (BitVec.ofNat 64 n)
  have val : s.reg counter + (-1#64) = BitVec.ofNat 64 n := by
    rw [count, BitVec.ofNat_add, BitVec.add_assoc]
    simp
  have update : (scalar (.addi counter counter (-1#64)) 2).step s = updated := by
    change (s.advance 2).put counter (s.reg counter + (-1#64)) = updated
    rw [val]
  have read : updated.reg counter = BitVec.ofNat 64 n := by simp [updated, nonzero]
  have eq_zero : BitVec.ofNat 64 n = 0#64 ↔ n = 0 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
    rfl
  change (scalar (.branch .ne counter 0 offset) 4).step
    ((scalar (.addi counter counter (-1#64)) 2).step s) = _
  rw [update]
  by_cases z : n = 0 <;>
    simp [scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Branch.taken, read, eq_zero, z,
      show updated.reg 0#5 = 0#64 from Crypto.RISCV64.reg_zero updated, updated]


theorem countdown_view (s : CPU) (counter : Reg) (offset : Addr)
    (nonzero : counter ≠ 0#5) (n : Nat) (fit : n < 2 ^ 64)
    (count : s.reg counter = BitVec.ofNat 64 (n + 1)) :
    let out := execute (countdownCode counter offset) s
    out.mem = s.mem ∧ (∀ r, r ≠ counter → out.reg r = s.reg r) ∧
      out.reg counter = BitVec.ofNat 64 n ∧ out.pc = s.pc + (if n = 0 then 6#64 else 2#64 + offset) := by
  let updated := (s.advance 2).put counter (BitVec.ofNat 64 n)
  have word : updated.reg counter = BitVec.ofNat 64 n := by simp [updated, nonzero]
  have other (r : Reg) (away : r ≠ counter) : updated.reg r = s.reg r := by
    change ((s.advance 2).put counter _).reg r = _
    rw [Crypto.RISCV64.reg_put, if_neg away, Crypto.RISCV64.reg_advance]
    split
    · rename_i zero
      rw [zero, Crypto.RISCV64.reg_zero]
    · rfl
  dsimp only
  rw [countdown_effect s counter offset nonzero n fit count]
  by_cases last : n = 0
  · rw [if_pos last, if_pos last]
    refine ⟨rfl, other, word, ?_⟩
    simp [BitVec.add_assoc]
  · rw [if_neg last, if_neg last]
    refine ⟨rfl, other, word, ?_⟩
    simp [BitVec.add_assoc]

end Crypto.SHA512Block.RISCV64
