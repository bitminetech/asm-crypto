import Proofs.Secp256k1Sign.Pick
import Proofs.Secp256k1Sign.Nonce

namespace Crypto.Secp256k1.Sign
open EthLib.Cryptography.Secp256k1 (Fn Fp Ecdsa.isLowS Point)
open EthLib.Cryptography.Rfc6979 (NonceState int2octets)
open Crypto.P256.ModAdd (Words subLimbs subLimbs_value)
open Crypto.Secp256k1.PublicKey (orderWords orderWords_value)
open Crypto.Kzg.FrFromBytes (borrow_limbs)

set_option maxRecDepth 20000
set_option maxHeartbeats 2500000
attribute [local irreducible] generatorX scalarCalls Point.mul

/-- Unselected slots can contain arbitrary old stack data. -/
def Slots.Bounded (a : Slots) : Prop :=
  a.full = true → a.x.toNat < Fp.modulus ∧ a.s.toNat < order

theorem draw_bounded (d e : Fn) (t : Nat) : (draw d e t).Bounded := by
  have hx : generatorX (operand t) < Fp.modulus := by
    rw [generatorX_eq _ (operand_bounds t).1]
    cases Point.mul (operand t) Point.generator with
    | infinity => decide +kernel
    | affine x _ => exact x.isLt
  have hs : scalarCalls (generatorX (operand t) % order) d.val e.val (operand t).val < order := by
    unfold scalarCalls
    exact product_lt _ _
  intro _
  simp only [draw,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_trans hx
    (by decide +kernel : Fp.modulus < 2^256)),Nat.mod_eq_of_lt (Nat.lt_trans hs
    (by decide +kernel : order < 2^256))]
  exact ⟨hx,hs⟩

theorem Slots.Bounded.merge {a b : Slots} (ha : a.Bounded) (hb : b.Bounded) :
    (a.merge b).Bounded := by
  by_cases full : a.full = true
  · simpa [Slots.merge,selectWord_eq,Slots.Bounded,full] using ha full
  · by_cases winner : b.full = true
    · simpa [Slots.merge,selectWord_eq,Slots.Bounded,full,winner] using hb winner
    · simp [Slots.Bounded,Slots.merge,full,winner]

theorem rounds_bounded (d e : Fn) (n : Nat) (state : NonceState) (a : Slots) (ha : a.Bounded) :
    (rounds d e n state a).2.Bounded := by
  induction n generalizing state a with
  | zero => exact ha
  | succ n ih =>
    rw [rounds]
    exact ih _ _ (ha.merge (draw_bounded d e _))

def complement (s : Words) := (subLimbs orderWords s).1

def lowWords (s : Words) : Words :=
  let d := complement s
  if (subLimbs d s).2 then d else s

theorem complement_value {s : Words} (h : s.value < order) :
    (complement s).value = order - s.value := by
  have noborrow : (subLimbs orderWords s).2 = false := by
    apply Bool.eq_false_iff.mpr
    intro borrow
    have inv := (borrow_limbs _ _).mp borrow
    rw [orderWords_value] at inv
    exact (Nat.not_lt_of_le (Nat.le_of_lt h)) inv
  have diff := subLimbs_value orderWords s
  rw [noborrow,orderWords_value,Bool.toNat_false,Nat.mul_zero,Nat.add_zero] at diff
  exact (Nat.eq_sub_of_add_eq diff)

theorem lowWords_value {s : Words} (h : s.value < order) :
    (lowWords s).value = min s.value (order - s.value) := by
  unfold lowWords
  dsimp only
  simp only [borrow_limbs,complement_value h]
  split
  · next lt => rw [complement_value h,Nat.min_eq_right (Nat.le_of_lt lt)]
  · next ge => rw [Nat.min_eq_left (Nat.le_of_not_lt ge)]

theorem exit_result (a : Slots) (ha : a.Bounded) (x s : Words)
    (rx : x.value = a.x.toNat) (rs : s.value = a.s.toNat) :
    let r := finish a.value
    r.status = (if a.full then if (subLimbs x orderWords).2 then 0 else 23 else 22) ∧
    r.output = (if a.full && (subLimbs x orderWords).2 then
      some (int2octets x.value ++ int2octets (lowWords s).value) else none) := by
  by_cases full : a.full = true
  · obtain ⟨hx,hs⟩ := ha full
    let v : Fn := Fin.ofNat _ a.s.toNat
    have val : v.val = s.value := by
      change a.s.toNat % order = s.value
      rw [Nat.mod_eq_of_lt hs,rs]
    have xv : (Fin.ofNat Fp.modulus a.x.toNat).val = x.value := by
      change a.x.toNat % Fp.modulus = x.value
      rw [Nat.mod_eq_of_lt hx,rx]
    have corr := low_min v
    rw [val] at corr
    simp only [Slots.value,full,if_true,finish,xv,Bool.true_and,borrow_limbs,orderWords_value]
    by_cases lt : x.value < order
    · rw [if_neg (Nat.not_le_of_gt lt), if_pos lt, if_pos lt]
      refine ⟨rfl,?_⟩
      have r : (Fin.ofNat Fn.modulus x.value).val = x.value := Nat.mod_eq_of_lt lt
      rw [Result.output,r,lowWords_value (rs ▸ hs),corr,← val]
    · rw [if_pos (Nat.le_of_not_lt lt), if_neg lt, if_neg lt]
      exact ⟨rfl,rfl⟩
  · simp [Slots.value,full,finish,Result.status,Result.output]

/-- The two branches on the terminal path reveal only the return status. -/
theorem exit_public (a b : Slots) (ha : a.Bounded) (hb : b.Bounded)
    (sameStatus : (finish a.value).status = (finish b.value).status) :
    a.full = b.full ∧ (a.full = true → (a.x.toNat < order ↔ b.x.toNat < order)) := by
  have status (s : Slots) (h : s.Bounded) :
      (finish s.value).status = if s.full then if s.x.toNat < order then 0 else 23 else 22 := by
    by_cases full : s.full = true
    · have x : (Fin.ofNat Fp.modulus s.x.toNat).val = s.x.toNat := Nat.mod_eq_of_lt (h full).1
      simp only [Slots.value, full, if_true, finish, x, order]
      by_cases lt : s.x.toNat < Fn.modulus
      · rw [if_neg (Nat.not_le_of_gt lt),if_pos lt]; rfl
      · rw [if_pos (Nat.le_of_not_lt lt),if_neg lt]; rfl
    · simp [Slots.value,full,finish,Result.status]
  rw [status a ha,status b hb] at sameStatus
  by_cases la : a.x.toNat < order <;> by_cases lb : b.x.toNat < order <;>
    cases x : a.full <;> cases y : b.full <;> simp [x,y,la,lb] at sameStatus ⊢

end Crypto.Secp256k1.Sign
