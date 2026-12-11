import Reference.X25519MulA24
import Proofs.X25519Add.FieldLayout
import Proofs.Poly1305.Words

namespace Crypto.X25519.MulA24

open Crypto.X25519.Add (Word Words Words.bytes B wordBound modulus packed addLimbs addLimbs_value
  addLastCarry38 mask38 mask38_value packed_sum packed_remainder packed_quotient ofLE_words
  foldCarry foldCarry_residue)
open Crypto.Poly1305 (mulWords mulWords_value packWords addWord addWord_value)

abbrev multiplier : Word := 121665

/-- One machine product column with the carry from lower limbs. -/
def scaleWord (a carry : Word) : Word × Word :=
  let pair := mulWords a multiplier
  let low := addWord pair.1 carry false
  (low.1, pair.2 + BitVec.ofNat 64 low.2.toNat)

theorem scaleWord_value (a carry : Word) :
    ((scaleWord a carry).1.toNat + B * (scaleWord a carry).2.toNat =
      a.toNat * factor + carry.toNat) := by
  let pair := mulWords a multiplier
  let low := addWord pair.1 carry false
  have product := mulWords_value a multiplier
  change pair.1.toNat + B * pair.2.toNat = a.toNat * factor at product
  have bound := a.isLt
  have top : pair.2.toNat < factor := by
    simp only [B, factor, Nat.reducePow] at product ⊢
    omega
  have lowEq := addWord_value pair.1 carry false
  change low.1.toNat + B * low.2.toNat = pair.1.toNat + carry.toNat + 0 at lowEq
  let bit : Word := BitVec.ofNat 64 low.2.toNat
  have bitNat : bit.toNat = low.2.toNat := by
    cases h : low.2 <;> simp [bit, h]
  have bitBound : low.2.toNat ≤ 1 := by cases low.2 <;> decide
  have fits : pair.2.toNat + bit.toNat < 2 ^ 64 := by
    rw [bitNat]
    simp only [factor] at top
    omega
  change low.1.toNat + B * (pair.2 + bit).toNat = a.toNat * factor + carry.toNat
  rw [BitVec.toNat_add_of_lt fits, bitNat]
  simp only [B, factor, Nat.reducePow] at product lowEq ⊢
  omega

theorem scaleWord_carry_bound (a carry : Word) (bound : carry.toNat < factor) :
    (scaleWord a carry).2.toNat < factor := by
  have equation := scaleWord_value a carry
  have fit := a.isLt
  simp only [B, factor, Nat.reducePow] at equation bound ⊢
  omega

def scaleLimbs (a : Words) : Words × Word :=
  let low := scaleWord a.low 0#64
  let midLow := scaleWord a.midLow low.2
  let midHigh := scaleWord a.midHigh midLow.2
  let high := scaleWord a.high midHigh.2
  (⟨low.1, midLow.1, midHigh.1, high.1⟩, high.2)

theorem scaleLimbs_value (a : Words) :
    (scaleLimbs a).1.value + wordBound * (scaleLimbs a).2.toNat = a.value * factor := by
  let low := scaleWord a.low 0#64
  let midLow := scaleWord a.midLow low.2
  let midHigh := scaleWord a.midHigh midLow.2
  let high := scaleWord a.high midHigh.2
  have lo := scaleWord_value a.low 0
  have ml := scaleWord_value a.midLow low.2
  have mh := scaleWord_value a.midHigh midLow.2
  have hi := scaleWord_value a.high midHigh.2
  change low.1.toNat + B * low.2.toNat = a.low.toNat * factor + 0 at lo
  change midLow.1.toNat + B * midLow.2.toNat = a.midLow.toNat * factor + low.2.toNat at ml
  change midHigh.1.toNat + B * midHigh.2.toNat = a.midHigh.toNat * factor + midLow.2.toNat at mh
  change high.1.toNat + B * high.2.toNat = a.high.toNat * factor + midHigh.2.toNat at hi
  change (⟨low.1, midLow.1, midHigh.1, high.1⟩ : Words).value + wordBound * high.2.toNat = _
  simp only [Words.value, wordBound, B, factor, Nat.reducePow] at lo ml mh hi ⊢
  omega

theorem scaleLimbs_top (a : Words) : (scaleLimbs a).2.toNat < factor := by
  have eq := scaleLimbs_value a
  have ha : a.value < wordBound := a.value_lt
  simp only [wordBound, factor, Nat.reducePow] at eq ha ⊢
  omega

theorem partial_high_bound (a : Word) : (mulWords a multiplier).2.toNat < factor := by
  have product := mulWords_value a multiplier
  have fit := a.isLt
  change (mulWords a multiplier).1.toNat + B * (mulWords a multiplier).2.toNat =
    a.toNat * factor at product
  simp only [B, factor, Nat.reducePow] at product ⊢
  omega

private theorem no_carry_add_zero (a : Word) : addWord a 0#64 false = (a, false) := by
  have bound := a.isLt
  simp [addWord, Crypto.Poly1305.radix, Nat.not_le_of_lt bound]

theorem scaleWord_zero (a : Word) : scaleWord a 0#64 = mulWords a multiplier := by
  simp only [scaleWord]
  rw [no_carry_add_zero]
  simp

private theorem merge_carry (a b : Word) (c : Bool) (bound : b.toNat < factor) :
    addWord a (b + BitVec.ofNat 64 c.toNat) false = addWord a b c := by
  let bit : Word := BitVec.ofNat 64 c.toNat
  have bitOfNat : bit.toNat = c.toNat := by cases c <;> decide
  have bitBound : c.toNat ≤ 1 := by cases c <;> decide
  have fits : b.toNat + bit.toNat < 2 ^ 64 := by rw [bitOfNat]; simp only [factor] at bound; omega
  simp [addWord, BitVec.toNat_add_of_lt fits, bitOfNat, bit, Nat.add_assoc]

/-- Column addition used when the ISA has a hardware carry flag. -/
def assembleColumns (lo ml mh hi : Word × Word) : Words × Word :=
  let second := addWord ml.1 lo.2 false
  let third := addWord mh.1 ml.2 second.2
  let fourth := addWord hi.1 mh.2 third.2
  (⟨lo.1, second.1, third.1, fourth.1⟩, hi.2 + BitVec.ofNat 64 fourth.2.toNat)

def productColumns (a : Words) : Words × Word :=
  assembleColumns (mulWords a.low multiplier) (mulWords a.midLow multiplier)
    (mulWords a.midHigh multiplier) (mulWords a.high multiplier)

theorem productColumns_eq (a : Words) : productColumns a = scaleLimbs a := by
  simp only [productColumns, assembleColumns, scaleLimbs, scaleWord]
  rw [no_carry_add_zero]
  simp only [show BitVec.ofNat 64 false.toNat = 0#64 from rfl, BitVec.add_zero]
  rw [merge_carry _ _ _ (partial_high_bound a.midLow),
      merge_carry _ _ _ (partial_high_bound a.midHigh)]

def reduceWide (x : Words × Word) : Words × Bool :=
  addLimbs x.1 ⟨x.2 * 38, 0, 0, 0⟩

theorem first_fold (a : Words) : packed (reduceWide (scaleLimbs a)) = foldCarry (a.value * factor) := by
  let x := scaleLimbs a
  have eq : x.1.value + wordBound * x.2.toNat = a.value * factor := scaleLimbs_value a
  have fit : x.1.value < wordBound := x.1.value_lt
  have top := scaleLimbs_top a
  have prod : (x.2 * 38#64).toNat = 38 * x.2.toNat := by
    rw [BitVec.toNat_mul_of_lt]
    · simp [Nat.mul_comm]
    · change x.2.toNat * 38 < 2 ^ 64
      change x.2.toNat < factor at top
      simp only [factor] at top
      omega
  change packed (reduceWide x) = _
  rw [reduceWide, packed_sum, ← eq, foldCarry, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt fit,
    Nat.add_mul_div_left _ _ (by decide : 0 < wordBound), Nat.div_eq_of_lt fit]
  simp [Words.value, prod]

theorem final_fold (x : Words × Bool) (bound : packed x < wordBound + 38 * factor) :
    (addLastCarry38 x).value = foldCarry (packed x) := by
  rw [foldCarry, packed_remainder, packed_quotient]
  have lowLe : x.1.low.toNat ≤ x.1.value := by
    simp only [Words.value]
    omega
  have fit : x.1.low.toNat + (mask38 x.2).toNat < 2 ^ 64 := by
    cases carry : x.2
    · simpa [carry, mask38] using x.1.low.isLt
    · have small : x.1.value < 38 * factor := by
        simp only [packed, carry, Bool.toNat_true, Nat.mul_one] at bound
        omega
      simp only [carry, mask38_value, Bool.toNat_true, Nat.mul_one, factor] at small ⊢
      omega
  simp only [addLastCarry38, Words.value, BitVec.toNat_add]
  rw [Nat.mod_eq_of_lt fit, mask38_value]
  omega

def result (a : Words) : Words := addLastCarry38 (reduceWide (scaleLimbs a))

theorem result_reference (a : Words) : RepresentsScale a.bytes (result a).bytes := by
  have bound : a.value < wordBound := a.value_lt
  unfold RepresentsScale scaledReference result
  rw [ofLE_words, ofLE_words, final_fold, first_fold, foldCarry_residue, foldCarry_residue]
  rw [first_fold]
  apply first_fold_bound
  simp only [factor]
  omega

structure FieldResult (a out : Crypto.X25519.Add.FieldElement) : Prop where
  exactRepresentative : EthLib.Base.ByteOrder.ofLE out = representative a
  bytes : out = reference a
  representativeBound : EthLib.Base.ByteOrder.ofLE out < 2 ^ 256
  field : fieldValue out = a24 * fieldValue a

theorem result_exact (a : Words) :
    FieldResult a.bytes (result a).bytes := by
  have bound : a.value < wordBound := a.value_lt
  have precise : EthLib.Base.ByteOrder.ofLE (result a).bytes = representative a.bytes := by
    rw [result, ofLE_words, representative, ofLE_words, final_fold, first_fold]
    rw [first_fold]
    apply first_fold_bound
    simp only [factor]
    omega
  refine ⟨precise, ?_, EthLib.Base.ByteOrder.ofLE_lt _, ?_⟩
  · rw [reference, ← precise, EthLib.Base.ByteOrder.toLE_ofLE]
  apply Fin.ext
  have congruence := result_reference a
  change EthLib.Base.ByteOrder.ofLE (result a).bytes % modulus =
    (factor % modulus * (EthLib.Base.ByteOrder.ofLE a.bytes % modulus)) % modulus
  rw [← Nat.mul_mod, Nat.mul_comm]
  exact congruence

end Crypto.X25519.MulA24
