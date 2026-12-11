import Proofs.Ed25519PointMul.Geometry
import Proofs.Ed25519PointAdd.Reference
import EthLib.Base.Proofs.ByteOrder

namespace Crypto.Ed25519.PointMul

open PointDouble (Extended fromBytes formed_iff)
open PointEncode (PointBytes WellFormed fields)
open EthLib.Base.ByteOrder (ofLE ofLE_lt)

abbrev ScalarBytes := Vector UInt8 32

def normalize (p : PointBytes) (hp : WellFormed p) : Affine :=
  Affine.normalize ((formed_iff p).mp hp)

/-- RFC 8032 scalar multiplication as repeated addition in the affine group. -/
def reference (scalar : ScalarBytes) (point : PointBytes) (valid : WellFormed point) : Affine :=
  ofLE scalar • normalize point valid

def ScalarBit (scalar : ScalarBytes) (index : Nat) : Bool :=
  decide (ofLE scalar / 2 ^ index % 2 = 1)

theorem scalarBit_byte (scalar : ScalarBytes) (i : Fin 256) :
    ScalarBit scalar i.val =
      (scalar[i.val / 8]'(by omega)).toBitVec.getLsbD (i.val % 8) := by
  unfold ScalarBit
  rw [← Nat.testBit_eq_decide_div_mod_eq]
  let j : Fin 32 := ⟨i.val / 8, by omega⟩
  have byte : scalar[j.val] = (EthLib.Base.ByteOrder.toLE 32 (ofLE scalar))[j.val] :=
    congrArg (fun bytes : ScalarBytes => bytes[j.val]) (EthLib.Base.ByteOrder.toLE_ofLE scalar).symm
  change _ = scalar[j.val].toBitVec.getLsbD (i.val % 8)
  rw [byte, EthLib.Base.ByteOrder.toLE_eq_div, Vector.getElem_ofFn]
  change (ofLE scalar).testBit i.val =
    (BitVec.ofNat 8 (ofLE scalar / 256 ^ j.val)).getLsbD (i.val % 8)
  have divisor : 256 ^ j.val = 2 ^ (8 * j.val) := Nat.pow_mul 2 8 j.val |>.symm
  rw [divisor, BitVec.getLsbD, BitVec.toNat_ofNat,
    Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  have low : i.val % 8 < 8 := Nat.mod_lt _ (by decide)
  simp [low, show i.val % 8 + 8 * j.val = i.val from Nat.mod_add_div _ _]

def Result (scalar : ScalarBytes) (point result : PointBytes) (valid : WellFormed point) : Prop :=
  ∃ formed : WellFormed result, normalize result formed = reference scalar point valid

def Prefix (scalar : ScalarBytes) (point accumulator : PointBytes) (valid : WellFormed point)
    (processed : Nat) : Prop :=
  ∃ formed : WellFormed accumulator,
    normalize accumulator formed = (ofLE scalar / 2 ^ (256 - processed)) • normalize point valid

theorem input_bound (scalar : ScalarBytes) : ofLE scalar < 2 ^ 256 := by
  exact (ofLE_lt scalar : _ < 256 ^ 32)

theorem prefix_initial {scalar point accumulator} (valid : WellFormed point)
    (formed : WellFormed accumulator) (neutral : (fromBytes accumulator).affine = (0, 1)) :
    Prefix scalar point accumulator valid 0 := by
  refine ⟨formed, ?_⟩
  rw [Nat.sub_zero, Nat.div_eq_of_lt (input_bound scalar), zero_nsmul]
  exact Affine.ext (congrArg Prod.fst neutral) (congrArg Prod.snd neutral)

private theorem prefix_value (scalar : ScalarBytes) {processed : Nat} (step : processed < 256) :
    ofLE scalar / 2 ^ (256 - (processed + 1)) =
      ofLE scalar / 2 ^ (256 - processed) + ofLE scalar / 2 ^ (256 - processed) +
        (if ScalarBit scalar (255 - processed) then 1 else 0) := by
  have hi : 256 - (processed + 1) = 255 - processed := by omega
  have power : 2 ^ (255 - processed) * 2 = 2 ^ (256 - processed) := by
    rw [← Nat.pow_succ, show (255 - processed).succ = 256 - processed by omega]
  rw [hi, ← power, ← Nat.div_div_eq_div_mul]
  unfold ScalarBit
  generalize ofLE scalar / 2 ^ (255 - processed) = n
  by_cases h : n % 2 = 1
  · simp only [h, decide_true, if_true]; omega
  · simp only [h, decide_false, Bool.false_eq_true, if_false]; omega

/-- The two child results and the local mask select realize one affine group
step. The invariant applies to every admitted projective representative. -/
theorem prefix_next {scalar : ScalarBytes} {point acc doubled added : PointBytes} {valid : WellFormed point}
    {processed : Nat} (step : processed < 256) (previous : Prefix scalar point acc valid processed)
    (doubleResult : (fields doubled).point = Crypto.Ed25519.PublicKey.double (fields acc).point)
    (addResult : (fields added).point = Crypto.Ed25519.PublicKey.add (fields doubled).point (fields point).point) :
    Prefix scalar point (if ScalarBit scalar (255 - processed) then added else doubled) valid (processed + 1) := by
  have ⟨good, ih⟩ := previous
  have ⟨gd, d⟩ := PointDouble.layout_result good doubleResult
  have ⟨ga, a⟩ := PointAdd.layout_result gd valid addResult
  rw [show PointDouble.affineDouble (fromBytes acc).affine.1 (fromBytes acc).affine.2 =
    ((normalize acc good + normalize acc good).x, (normalize acc good + normalize acc good).y)
      from affineDouble_eq_add (normalize acc good)] at d
  have doubledNorm : normalize doubled gd = normalize acc good + normalize acc good :=
    Affine.ext (congrArg Prod.fst d) (congrArg Prod.snd d)
  have addedNorm : normalize added ga = normalize doubled gd + normalize point valid :=
    Affine.ext (congrArg Prod.fst a) (congrArg Prod.snd a)
  unfold Prefix
  rw [prefix_value scalar step]
  by_cases bit : ScalarBit scalar (255 - processed) = true
  · simp only [bit, if_true]
    exact ⟨ga, by rw [addedNorm, doubledNorm, ih, add_nsmul, add_nsmul, one_nsmul]⟩
  · simp only [bit, Bool.false_eq_true, if_false, Nat.add_zero]
    exact ⟨gd, by rw [doubledNorm, ih, add_nsmul]⟩

theorem prefix_complete {scalar point accumulator valid}
    (complete : Prefix scalar point accumulator valid 256) : Result scalar point accumulator valid := by
  simpa [Prefix, Result, reference] using complete

end Crypto.Ed25519.PointMul
