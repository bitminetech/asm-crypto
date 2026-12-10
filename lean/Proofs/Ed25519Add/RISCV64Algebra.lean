import Proofs.X25519Add.Limbs
import Proofs.Poly1305.RISCV64Emit

namespace Crypto.Ed25519.Add.RISCV64
open Crypto.X25519.Add

open Crypto.Poly1305 (addWord addWord_value addWord_add)
open Crypto.Poly1305.RISCV64 (carry_bit_right add_flag)

private theorem word_carry_injective (a b : Word × Bool)
    (h : a.1.toNat + B * a.2.toNat = b.1.toNat + B * b.2.toNat) : a = b := by
  have ha : a.1.toNat < B := a.1.isLt
  have hb : b.1.toNat < B := b.1.isLt
  apply Prod.ext
  · apply BitVec.eq_of_toNat_eq
    cases left : a.2 <;> cases right : b.2 <;>
      simp only [left, right, Bool.toNat_false, Bool.toNat_true, Nat.mul_one, Nat.mul_zero] at h <;> omega
  · cases left : a.2 <;> cases right : b.2 <;>
      simp only [left, right, Bool.toNat_false, Bool.toNat_true, Nat.mul_one, Nat.mul_zero] at h ⊢ <;> omega

theorem split_add (a b : Word) (carry : Bool) :
    let first := addWord a b false
    let second := addWord first.1 0#64 carry
    (second.1, first.2 || second.2) = addWord a b carry := by
  let first := addWord a b false
  let second := addWord first.1 0#64 carry
  have f : first.1.toNat + B * first.2.toNat = a.toNat + b.toNat := addWord_value a b false
  have s : second.1.toNat + B * second.2.toNat = first.1.toNat + carry.toNat := by
    simpa only [BitVec.toNat_zero, Nat.add_zero] using addWord_value first.1 0#64 carry
  have c : (addWord a b carry).1.toNat + B * (addWord a b carry).2.toNat =
      a.toNat + b.toNat + carry.toNat := addWord_value a b carry
  have boundA : a.toNat < B := a.isLt
  have boundB : b.toNat < B := b.isLt
  have boundC : carry.toNat ≤ 1 := by cases carry <;> decide
  have merged : (first.2 || second.2).toNat = first.2.toNat + second.2.toNat := by
    cases cf : first.2 <;> cases cs : second.2 <;>
      simp only [cf, cs, Bool.toNat_false, Bool.toNat_true, Bool.false_or, Bool.true_or,
        Nat.mul_zero, Nat.mul_one, Nat.zero_add, Nat.add_zero] at f s ⊢ <;> omega
  apply word_carry_injective
  change second.1.toNat + B * (first.2 || second.2).toNat = _
  rw [merged, Nat.mul_add]
  omega

private theorem merge_flag (a b : Bool) :
    BitVec.ofNat 64 a.toNat ||| BitVec.ofNat 64 b.toNat = BitVec.ofNat 64 (a || b).toNat := by
  cases a <;> cases b <;> decide

/-- RISC-V uses two ordinary additions and observes each carry with SLTU. -/
theorem rv_add_word (a b : Word) (c : Bool) :
    let first := a + b
    let full := first + BitVec.ofNat 64 c.toNat
    let c₁ := if first.toNat < b.toNat then 1#64 else 0#64
    let c₂ := if full.toNat < (BitVec.ofNat 64 c.toNat).toNat then 1#64 else 0#64
    (full, c₁ ||| c₂) = ((addWord a b c).1, BitVec.ofNat 64 (addWord a b c).2.toNat) := by
  have together := congrArg (fun (r : Word × Bool) => (r.1, BitVec.ofNat 64 r.2.toNat)) (split_add a b c)
  simp only [addWord_add] at together
  have full : (addWord (a + b) 0#64 c).1 = a + b + BitVec.ofNat 64 c.toNat := by
    rw [← add_flag, addWord_add]
  dsimp only
  rw [carry_bit_right, carry_bit_right, add_flag, merge_flag, ← full]
  exact together

theorem final_full_folds (a b : Words) :
    (addCarry38 (addCarry38 (addLimbs a b))).1.value % modulus =
      (a.value + b.value) % modulus := by
  let final := addCarry38 (addCarry38 (addLimbs a b))
  have total : packed final = foldCarry (foldCarry (a.value + b.value)) := by
    simp only [final, packed_fold, packed_sum]
  have ha : a.value < wordBound := a.value_lt
  have hb : b.value < wordBound := b.value_lt
  have bound : packed final < wordBound := by
    rw [total]
    exact foldCarry_twice_bound _ (by omega)
  change final.1.value % modulus = _
  rw [← packed_remainder final, Nat.mod_eq_of_lt bound, total, foldCarry_residue, foldCarry_residue]

end Crypto.Ed25519.Add.RISCV64
