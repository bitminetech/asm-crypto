import Proofs.Poly1305.Emit

namespace Crypto.Poly1305

def mulLow (a b : Word) : Word := (mulWords a b).1

def columns (h0 h1 h2 r0 r1 scale : Word) : Word × (Word × Word) :=
  let d0 := addPair (mulWords h0 r0) (mulWords h1 scale)
  let cross := addPair (mulWords h0 r1) (mulWords h1 r0)
  let d1 := addPair cross (mulLow h2 scale, 0#64)
  let middle := addPair d1 (d0.2, 0#64)
  (d0.1, middle.1, mulLow h2 r0 + middle.2)

theorem packWords_low (a b : Word) : packWords a b % radix = a.toNat := by
  unfold packWords
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show a.toNat < radix from a.isLt)]

theorem packWords_high (a b : Word) : packWords a b / radix = b.toNat := by
  unfold packWords
  rw [Nat.add_mul_div_left _ _ radix_positive,
    Nat.div_eq_of_lt (show a.toNat < radix from a.isLt), Nat.zero_add]

private theorem low_product_exact (a b : Word) (fit : a.toNat * b.toNat < radix) :
    (mulLow a b).toNat = a.toNat * b.toNat := Nat.mod_eq_of_lt fit

theorem add_exact (a b : Word) (fit : a.toNat + b.toNat < radix) :
    (a + b).toNat = a.toNat + b.toNat := Nat.mod_eq_of_lt fit

theorem columns_value (h0 h1 h2 r0 r1 scale : Word)
    (scaleValue : scale.toNat = r1.toNat + r1.toNat / 4)
    (fit : ProductBounds h0.toNat h1.toNat h2.toNat r0.toNat r1.toNat) :
    let d := products h0.toNat h1.toNat h2.toNat r0.toNat r1.toNat
    let m := d.2.1 + d.1 / radix
    let result := columns h0 h1 h2 r0 r1 scale
    result.1.toNat = d.1 % radix ∧ result.2.1.toNat = m % radix ∧
      result.2.2.toNat = d.2.2 + m / radix := by
  let d0 := addPair (mulWords h0 r0) (mulWords h1 scale)
  let cross := addPair (mulWords h0 r1) (mulWords h1 r0)
  let d1 := addPair cross (mulLow h2 scale, 0#64)
  let middle := addPair d1 (d0.2, 0#64)
  let p := products h0.toNat h1.toNat h2.toNat r0.toNat r1.toNat
  have d0Value : packWords d0.1 d0.2 = p.1 := by
    have bound := fit.loColumn
    apply (addPair_value _ _ (by rw [mulWords_value, mulWords_value, scaleValue]; exact bound)).trans
    rw [mulWords_value, mulWords_value, scaleValue]
    rfl
  have lower := congrArg (· % radix) d0Value
  have upper := congrArg (· / radix) d0Value
  change packWords d0.1 d0.2 % radix = p.1 % radix at lower
  change packWords d0.1 d0.2 / radix = p.1 / radix at upper
  rw [packWords_low] at lower
  rw [packWords_high] at upper
  have small := fit.midColumn
  have pairRoom : radix * (radix / 4) ≤ radix ^ 2 := by decide
  have midRoom := small.trans_le pairRoom
  have aBound : h0.toNat * r1.toNat + h1.toNat * r0.toNat < radix ^ 2 := by
    change h0.toNat * r1.toNat + h1.toNat * r0.toNat + h2.toNat * (r1.toNat + r1.toNat / 4) + p.1 / radix < _ at midRoom
    omega
  have crossValue : packWords cross.1 cross.2 = h0.toNat * r1.toNat + h1.toNat * r0.toNat := by
    rw [addPair_value _ _ (by rw [mulWords_value, mulWords_value]; exact aBound), mulWords_value, mulWords_value]
  have scaleTerm : packWords (mulLow h2 scale) 0#64 = h2.toNat * scale.toNat := by
    have fitScale : h2.toNat * scale.toNat < radix := by rw [scaleValue]; exact fit.highByS1
    simp [packWords, low_product_exact _ _ fitScale]
  have d1Fits : packWords cross.1 cross.2 + packWords (mulLow h2 scale) 0#64 < radix ^ 2 := by
    rw [crossValue, scaleTerm, scaleValue]
    change h0.toNat * r1.toNat + h1.toNat * r0.toNat + h2.toNat * (r1.toNat + r1.toNat / 4) + p.1 / radix < _ at midRoom
    omega
  have d1Value : packWords d1.1 d1.2 = p.2.1 := by
    rw [addPair_value _ _ d1Fits, crossValue, scaleTerm, scaleValue]
    rfl
  have carryValue : packWords d0.2 0#64 = p.1 / radix := by simp [packWords, upper]
  have middleFits : packWords d1.1 d1.2 + packWords d0.2 0#64 < radix ^ 2 := by
    rw [d1Value, carryValue]
    exact midRoom
  have middleValue : packWords middle.1 middle.2 = p.2.1 + p.1 / radix := by
    rw [addPair_value _ _ middleFits, d1Value, carryValue]
  have midLo := congrArg (· % radix) middleValue
  have midHi := congrArg (· / radix) middleValue
  change packWords middle.1 middle.2 % radix = _ at midLo
  change packWords middle.1 middle.2 / radix = _ at midHi
  rw [packWords_low] at midLo
  rw [packWords_high] at midHi
  refine ⟨lower, midLo, ?_⟩
  change (mulLow h2 r0 + middle.2).toNat = _
  have hiFit : (mulLow h2 r0).toNat + middle.2.toNat < radix := by
    rw [low_product_exact _ _ fit.highByR0, midHi]
    exact fit.highColumn
  rw [add_exact _ _ hiFit, low_product_exact _ _ fit.highByR0, midHi]
  rfl

def foldColumn (lo mid hi : Word) : Word × (Word × Word) :=
  let correction := (hi &&& 0xfffffffffffffffc#64) + (hi >>> (2 : Nat))
  let low := addWord lo correction false
  let middle := addWord mid 0#64 low.2
  (low.1, middle.1, (hi &&& 3#64) + BitVec.ofNat 64 middle.2.toNat)

theorem foldColumn_value (lo mid hi : Word)
    (room : 5 * (hi.toNat / 4) < radix) :
    accValue (foldColumn lo mid hi).1 (foldColumn lo mid hi).2.1 (foldColumn lo mid hi).2.2 =
      foldHigh lo.toNat mid.toNat hi.toNat := by
  let correction := (hi &&& 0xfffffffffffffffc#64) + (hi >>> (2 : Nat))
  let low := addWord lo correction false
  let middle := addWord mid 0#64 low.2
  let top := (hi &&& 3#64) + BitVec.ofNat 64 middle.2.toNat
  have normalized : (hi &&& 0xfffffffffffffffc#64) = (hi >>> (2 : Nat)) <<< (2 : Nat) := by bv_kernel
  have hiFit := hi.isLt
  have shifted : (hi >>> (2 : Nat)).toNat = hi.toNat / 4 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have cleared : (hi &&& 0xfffffffffffffffc#64).toNat = 4 * (hi.toNat / 4) := by
    rw [normalized, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, shifted, Nat.mul_comm,
      Nat.mod_eq_of_lt (by omega)]
  have corr : correction.toNat = 5 * (hi.toNat / 4) := by
    unfold correction
    rw [BitVec.toNat_add, cleared, shifted, Nat.mod_eq_of_lt (by change 4 * (hi.toNat / 4) + hi.toNat / 4 < radix; omega)]
    omega
  have mask : (hi &&& 3#64).toNat = hi.toNat % 4 := by
    have bits : (hi &&& 3#64) = ((hi.setWidth 2).zeroExtend 64 : Word) := by bv_kernel
    rw [bits, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    omega
  have cFit : middle.2.toNat ≤ 1 := by cases middle.2 <;> decide
  have topValue : top.toNat = hi.toNat % 4 + middle.2.toNat := by
    unfold top
    rw [BitVec.toNat_add, mask, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : middle.2.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  have lowValue := addWord_value lo correction false
  have midValue := addWord_value mid 0#64 low.2
  change low.1.toNat + radix * low.2.toNat = lo.toNat + correction.toNat + 0 at lowValue
  change middle.1.toNat + radix * middle.2.toNat = mid.toNat + 0 + low.2.toNat at midValue
  change limbs low.1.toNat middle.1.toNat top.toNat = _
  rw [topValue]
  unfold foldHigh limbs
  calc
    _ = low.1.toNat + radix * (middle.1.toNat + radix * middle.2.toNat) + radix ^ 2 * (hi.toNat % 4) := by ring
    _ = low.1.toNat + radix * low.2.toNat + radix * mid.toNat + radix ^ 2 * (hi.toNat % 4) := by rw [midValue]; ring
    _ = _ := by rw [lowValue, corr]; ring

def addBlock (h0 h1 h2 m0 m1 : Word) (pad : Bool) : Word × (Word × Word) :=
  let lo := addWord h0 m0 false
  let mid := addWord h1 m1 lo.2
  let hi := addWord h2 (BitVec.ofNat 64 pad.toNat) mid.2
  (lo.1, mid.1, hi.1)

theorem addBlock_value (h0 h1 h2 m0 m1 : Word) (pad : Bool) (h2Fit : h2.toNat < 5) :
    let out := addBlock h0 h1 h2 m0 m1 pad
    accValue out.1 out.2.1 out.2.2 = accValue h0 h1 h2 + packWords m0 m1 + radix ^ 2 * pad.toNat := by
  let lo := addWord h0 m0 false
  let mid := addWord h1 m1 lo.2
  let hi := addWord h2 (BitVec.ofNat 64 pad.toNat) mid.2
  have loValue := addWord_value h0 m0 false
  have midValue := addWord_value h1 m1 lo.2
  change lo.1.toNat + radix * lo.2.toNat = h0.toNat + m0.toNat + 0 at loValue
  change mid.1.toNat + radix * mid.2.toNat = h1.toNat + m1.toNat + lo.2.toNat at midValue
  have prevFit : mid.2.toNat ≤ 1 := by cases mid.2 <;> decide
  have padFit : pad.toNat ≤ 1 := by cases pad <;> decide
  have plus : hi.1.toNat = h2.toNat + pad.toNat + mid.2.toNat := by
    unfold hi addWord
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pad.toNat < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega)
  change limbs lo.1.toNat mid.1.toNat hi.1.toNat = _
  rw [plus]
  unfold accValue limbs packWords
  calc
    _ = lo.1.toNat + radix * (mid.1.toNat + radix * mid.2.toNat) +
        radix ^ 2 * (h2.toNat + pad.toNat) := by ring
    _ = lo.1.toNat + radix * lo.2.toNat + radix * (h1.toNat + m1.toNat) +
        radix ^ 2 * (h2.toNat + pad.toNat) := by rw [midValue]; ring
    _ = _ := by rw [loValue]; ring

theorem accValue_split (lo mid hi : Word) :
    let n := accValue lo mid hi
    n % radix = lo.toNat ∧ n / radix % radix = mid.toNat ∧ n / radix ^ 2 = hi.toNat := by
  let n := accValue lo mid hi
  have d : n = lo.toNat + radix * (mid.toNat + radix * hi.toNat) := by
    unfold n accValue limbs
    ring
  have carry : n / radix = mid.toNat + radix * hi.toNat := by
    rw [d, Nat.add_mul_div_left _ _ radix_positive, Nat.div_eq_of_lt (show lo.toNat < radix from lo.isLt), Nat.zero_add]
  change n % radix = _ ∧ n / radix % radix = _ ∧ n / radix ^ 2 = _
  refine ⟨?_, ?_, ?_⟩
  · rw [d, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show lo.toNat < radix from lo.isLt)]
  · rw [carry, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show mid.toNat < radix from mid.isLt)]
  · rw [pow_two, ← Nat.div_div_eq_div_mul, carry, Nat.add_mul_div_left _ _ radix_positive,
      Nat.div_eq_of_lt (show mid.toNat < radix from mid.isLt), Nat.zero_add]

theorem multiplyFold_words (h0 h1 h2 r0 r1 scale : Word)
    (scaleValue : scale.toNat = r1.toNat + r1.toNat / 4)
    (fit : ProductBounds h0.toNat h1.toNat h2.toNat r0.toNat r1.toNat) :
    let tuple := columns h0 h1 h2 r0 r1 scale
    let limbs := foldColumn tuple.1 tuple.2.1 tuple.2.2
    accValue limbs.1 limbs.2.1 limbs.2.2 = multiplyFold h0.toNat h1.toNat h2.toNat r0.toNat r1.toNat := by
  obtain ⟨first, second, third⟩ := columns_value h0 h1 h2 r0 r1 scale scaleValue fit
  have bound : 5 * ((columns h0 h1 h2 r0 r1 scale).2.2.toNat / 4) < radix := by
    rw [third]
    exact fit.correction
  dsimp only
  rw [foldColumn_value _ _ _ bound, first, second, third]
  rfl

theorem foldedStep_words (h0 h1 h2 m0 m1 r0 r1 scaleWord : Word) (pad : Bool)
    (small0 : r0.toNat < 2 ^ 60) (small1 : r1.toNat < 2 ^ 60)
    (scale : scaleWord.toNat = r1.toNat + r1.toNat / 4)
    (bounded : accValue h0 h1 h2 < 4 * radix ^ 2 + radix) :
    let added := addBlock h0 h1 h2 m0 m1 pad
    let product := columns added.1 added.2.1 added.2.2 r0 r1 scaleWord
    let out := foldColumn product.1 product.2.1 product.2.2
    accValue out.1 out.2.1 out.2.2 = foldedStep r0.toNat r1.toNat (accValue h0 h1 h2) (packWords m0 m1) pad := by
  let added := addBlock h0 h1 h2 m0 m1 pad
  obtain ⟨_, _, high⟩ := accValue_split h0 h1 h2
  have fit : h2.toNat < 5 := by
    rw [← high]
    exact Nat.lt_succ_of_le (folded_high_limb bounded)
  have addedValue := addBlock_value h0 h1 h2 m0 m1 pad fit
  have top : added.2.2.toNat < 7 := by
    obtain ⟨_, _, highAdd⟩ := accValue_split added.1 added.2.1 added.2.2
    rw [← highAdd, addedValue]
    have text := packWords_lt m0 m1
    have bit : pad.toNat ≤ 1 := by cases pad <;> decide
    have padding := Nat.mul_le_mul_left (radix ^ 2) bit
    rw [Nat.mul_one] at padding
    unfold radix at bounded text padding ⊢
    omega
  have fits := product_bounds (show added.1.toNat < radix from added.1.isLt)
    (show added.2.1.toNat < radix from added.2.1.isLt) top small0 small1
  have multiply := multiplyFold_words added.1 added.2.1 added.2.2 r0 r1 scaleWord scale fits
  have padTerm : radix ^ 2 * pad.toNat = if pad then radix ^ 2 else 0 := by cases pad <;> simp
  have cuts := accValue_split added.1 added.2.1 added.2.2
  rw [addedValue, padTerm] at cuts
  obtain ⟨x0, x1, x2⟩ := cuts
  dsimp only
  rw [multiply]
  simp only [foldedStep]
  change _ = multiplyFold ((accValue h0 h1 h2 + packWords m0 m1 + if pad then radix ^ 2 else 0) % radix)
    _ _ _ _
  rw [x0, x1, x2]

end Crypto.Poly1305
