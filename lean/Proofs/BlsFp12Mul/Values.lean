import Reference.BlsFp12Mul
import Proofs.BlsFp6Mul.EthLibAdapter
import Proofs.BlsFp6Neg.NestedMemory
import Reference.BlsFp6Add
import Reference.BlsFp6Sub

namespace Crypto.BlsFp12Mul

open Crypto.BlsFp6Neg (Coefficients)
open Crypto.BlsFp6Mul (toFp6 fromFp6 toFp2 fromFp2 toFp fromFp fromFp_toFp fp2_add fp2_sub
  fp2_nonresidue canonical coefficients reduced)
open Crypto.BlsFpNeg (modulus ofLE_words)
open EthLib.Cryptography.Bls (Fp Fp2 Fp6)
open EthLib.Cryptography.Montgomery (Limbs)

set_option maxRecDepth 16000
set_option maxHeartbeats 3500000

private theorem fp_injective : Function.Injective fromFp := by
  intro a b equal
  have same : a.limbs = b.limbs := Limbs.val_injective equal
  cases a
  cases b
  cases same
  rfl

private theorem fp2_injective : Function.Injective fromFp2 := by
  intro a b equal
  change (fromFp a.c0, fromFp a.c1) = (fromFp b.c0, fromFp b.c1) at equal
  obtain ⟨lo, hi⟩ := Prod.mk.inj equal
  have low : a.c0 = b.c0 := fp_injective lo
  have high : a.c1 = b.c1 := fp_injective hi
  cases a
  cases b
  cases low
  cases high
  rfl

theorem fromFp6_injective : Function.Injective fromFp6 := by
  intro a b equal
  change (fromFp2 a.c0, fromFp2 a.c1, fromFp2 a.c2) =
    (fromFp2 b.c0, fromFp2 b.c1, fromFp2 b.c2) at equal
  obtain ⟨low, remaining⟩ := Prod.mk.inj equal
  obtain ⟨middle, high⟩ := Prod.mk.inj remaining
  have lo : a.c0 = b.c0 := fp2_injective low
  have med : a.c1 = b.c1 := fp2_injective middle
  have hi : a.c2 = b.c2 := fp2_injective high
  cases a
  cases b
  cases lo
  cases med
  cases hi
  rfl

theorem decode_canonical (a : Coefficients) : canonical a.bytes ↔ a.canonical := by
  constructor
  · intro good
    exact ⟨by simpa only [coefficients, BlsFp6MulV.representative, BlsFp2Add.Coefficients.bytes,
        Coefficients.bytes, ofLE_words] using good 0,
      by simpa only [coefficients, BlsFp6MulV.representative, BlsFp2Add.Coefficients.bytes,
        Coefficients.bytes, ofLE_words] using good 1,
      by simpa only [coefficients, BlsFp6MulV.representative, BlsFp2Add.Coefficients.bytes,
        Coefficients.bytes, ofLE_words] using good 2⟩
  · intro good i
    fin_cases i
    · simpa only [coefficients, BlsFp6MulV.representative, BlsFp2Add.Coefficients.bytes,
        Coefficients.bytes, ofLE_words] using good.1
    · simpa only [coefficients, BlsFp6MulV.representative, BlsFp2Add.Coefficients.bytes,
        Coefficients.bytes, ofLE_words] using good.2.1
    · simpa only [coefficients, BlsFp6MulV.representative, BlsFp2Add.Coefficients.bytes,
        Coefficients.bytes, ofLE_words] using good.2.2

theorem decoded_values (a : Coefficients) (good : a.canonical) :
    fromFp6 (toFp6 a.bytes) = a.values := by
  have group (q : Crypto.BlsFp2Add.Coefficients) (h : q.canonical) :
      fromFp2 (toFp2 (BlsFp6MulV.representative q.bytes)) = q.values := by
    unfold fromFp2 toFp2 BlsFp6MulV.representative
    simp only [BlsFp2Add.Coefficients.bytes, BlsFp2Add.Coefficients.values, ofLE_words, fromFp_toFp,
      Nat.mod_eq_of_lt h.1, Nat.mod_eq_of_lt h.2]
  exact Prod.ext (group a.c0 good.1) (Prod.ext (group a.c1 good.2.1) (group a.c2 good.2.2))

theorem recovered_value (a : Coefficients) (good : a.canonical) (q : Fp6) (sound : a.values = fromFp6 q) :
    toFp6 a.bytes = q := fromFp6_injective ((decoded_values a good).trans sound)

theorem validated_output (a : Coefficients) (q : Fp6) (sound : a.values = fromFp6 q) :
    a.canonical := by
  have h0 := congrArg Prod.fst sound
  have h1 := congrArg (fun v : Crypto.BlsFp6Neg.Value => v.2.1) sound
  have h2 := congrArg (fun v : Crypto.BlsFp6Neg.Value => v.2.2) sound
  have good (r : Crypto.BlsFp2Add.Coefficients) (c : Fp2) (h : r.values = fromFp2 c) : r.canonical := by
    have low : r.c0.value = fromFp c.c0 := congrArg Prod.fst h
    have high : r.c1.value = fromFp c.c1 := congrArg Prod.snd h
    change r.c0.value < modulus ∧ r.c1.value < modulus
    rw [low, high]
    exact ⟨c.c0.lt, c.c1.lt⟩
  exact ⟨good _ _ h0, good _ _ h1, good _ _ h2⟩

theorem value_add (a b : Coefficients) (ha : a.canonical) (hb : b.canonical) :
    fromFp6 (toFp6 a.bytes + toFp6 b.bytes) =
      BlsFp6Add.reference ⟨a.c0.bytes, a.c1.bytes, a.c2.bytes⟩ ⟨b.c0.bytes, b.c1.bytes, b.c2.bytes⟩ := by
  have left := decoded_values a ha
  have right := decoded_values b hb
  change (fromFp2 (toFp6 a.bytes).c0, fromFp2 (toFp6 a.bytes).c1, fromFp2 (toFp6 a.bytes).c2) =
    (a.c0.values, a.c1.values, a.c2.values) at left
  change (fromFp2 (toFp6 b.bytes).c0, fromFp2 (toFp6 b.bytes).c1, fromFp2 (toFp6 b.bytes).c2) =
    (b.c0.values, b.c1.values, b.c2.values) at right
  change (fromFp2 ((toFp6 a.bytes).c0 + (toFp6 b.bytes).c0), fromFp2 ((toFp6 a.bytes).c1 + (toFp6 b.bytes).c1),
    fromFp2 ((toFp6 a.bytes).c2 + (toFp6 b.bytes).c2)) = _
  simp only [fp2_add, (Prod.mk.inj left).1, (Prod.mk.inj (Prod.mk.inj left).2).1, (Prod.mk.inj (Prod.mk.inj left).2).2,
    (Prod.mk.inj right).1, (Prod.mk.inj (Prod.mk.inj right).2).1, (Prod.mk.inj (Prod.mk.inj right).2).2,
    BlsFp6Add.reference, BlsFp2Add.reference, BlsFpAdd.reference, BlsFp6Mul.add,
    BlsFp2Add.Coefficients.values, BlsFp2Add.Coefficients.bytes, ofLE_words]

theorem value_sub (a b : Coefficients) (ha : a.canonical) (hb : b.canonical) :
    fromFp6 (toFp6 a.bytes - toFp6 b.bytes) =
      BlsFp6Sub.reference ⟨a.c0.bytes, a.c1.bytes, a.c2.bytes⟩ ⟨b.c0.bytes, b.c1.bytes, b.c2.bytes⟩ := by
  have left := decoded_values a ha
  have right := decoded_values b hb
  change (fromFp2 (toFp6 a.bytes).c0, fromFp2 (toFp6 a.bytes).c1, fromFp2 (toFp6 a.bytes).c2) =
    (a.c0.values, a.c1.values, a.c2.values) at left
  change (fromFp2 (toFp6 b.bytes).c0, fromFp2 (toFp6 b.bytes).c1, fromFp2 (toFp6 b.bytes).c2) =
    (b.c0.values, b.c1.values, b.c2.values) at right
  change (fromFp2 ((toFp6 a.bytes).c0 - (toFp6 b.bytes).c0), fromFp2 ((toFp6 a.bytes).c1 - (toFp6 b.bytes).c1),
    fromFp2 ((toFp6 a.bytes).c2 - (toFp6 b.bytes).c2)) = _
  simp only [fp2_sub, (Prod.mk.inj left).1, (Prod.mk.inj (Prod.mk.inj left).2).1, (Prod.mk.inj (Prod.mk.inj left).2).2,
    (Prod.mk.inj right).1, (Prod.mk.inj (Prod.mk.inj right).2).1, (Prod.mk.inj (Prod.mk.inj right).2).2,
    BlsFp6Sub.reference, BlsFp2Sub.reference, BlsFpSub.reference, BlsFp6Mul.subtract, BlsFp2Mul.subtract,
    BlsFp2Add.Coefficients.values, BlsFp2Add.Coefficients.bytes, ofLE_words]

theorem value_rotate (a : Coefficients) (ha : a.canonical) :
    fromFp6 (toFp6 a.bytes).mulByV = BlsFp6MulV.reference a.bytes := by
  have dec := decoded_values a ha
  change (fromFp2 (toFp6 a.bytes).c0, fromFp2 (toFp6 a.bytes).c1, fromFp2 (toFp6 a.bytes).c2) =
    (a.c0.values, a.c1.values, a.c2.values) at dec
  change (fromFp2 (toFp6 a.bytes).c2.mulByOnePlusI, fromFp2 (toFp6 a.bytes).c0, fromFp2 (toFp6 a.bytes).c1) = _
  rw [fp2_nonresidue, (Prod.mk.inj dec).1, (Prod.mk.inj (Prod.mk.inj dec).2).1,
    (Prod.mk.inj (Prod.mk.inj dec).2).2]
  simp only [BlsFp6MulV.reference, BlsFp6MulV.representative, BlsFp2MulNr.reference,
    BlsFp6Mul.nonresidue, BlsFp2Add.Coefficients.bytes, BlsFp2Add.Coefficients.values, Coefficients.bytes, ofLE_words]

end Crypto.BlsFp12Mul
