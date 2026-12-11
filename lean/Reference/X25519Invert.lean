import Reference.X25519MulStandard
import EthLib.Base.Proofs.ByteOrder
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.IntervalCases

namespace Crypto.X25519.Invert

open Crypto.X25519.Add (FieldElement modulus)
open EthLib.Base.ByteOrder (ofLE)

def exponent : Nat := modulus - 2

def inverseReference (a : FieldElement) : Nat := ofLE a ^ exponent % modulus

def RepresentsInverse (a out : FieldElement) : Prop :=
  ofLE out % modulus = inverseReference a

def powerRounds (a : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | n + 1, e =>
      let previous := powerRounds a n (e / 2)
      let square := previous * previous % modulus
      if e % 2 = 1 then square * a % modulus else square

private theorem modReduce (x : Nat) : x % modulus ≡ x [MOD modulus] :=
  Nat.mod_mod x modulus

theorem powerRounds_correct (a n e : Nat) (fit : e < 2 ^ n) :
    powerRounds a n e ≡ a ^ e [MOD modulus] := by
  induction n generalizing e with
  | zero =>
    have : e = 0 := by omega
    subst e
    simp [powerRounds, Nat.ModEq.refl]
  | succ n ih =>
    have half : e / 2 < 2 ^ n := by
      rw [Nat.pow_succ] at fit
      omega
    have previous := ih (e / 2) half
    let p := powerRounds a n (e / 2)
    have square : (p * p) % modulus ≡ a ^ (e / 2 * 2) [MOD modulus] := by
      rw [pow_mul, pow_two]
      exact (modReduce (p * p)).trans (previous.mul previous)
    unfold powerRounds
    split
    next odd =>
      have h : e = e / 2 * 2 + 1 := by omega
      have product := (modReduce ((p * p) % modulus * a)).trans (square.mul (Nat.ModEq.refl a))
      calc
        _ ≡ a ^ (e / 2 * 2) * a [MOD modulus] := product
        _ = a ^ (e / 2 * 2 + 1) := (pow_succ a (e / 2 * 2)).symm
        _ = a ^ e := congrArg (fun k => a ^ k) h.symm
    next even =>
      have h : e / 2 * 2 = e := by omega
      simpa only [h] using square

theorem inverseReference_rounds (a : FieldElement) :
    powerRounds (ofLE a) 255 exponent % modulus = inverseReference a :=
  powerRounds_correct (ofLE a) 255 exponent (by decide +kernel)


/-- The exact unsigned integer written by the linked squaring and multiplication schedule. -/
def representativeRounds (a : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | n + 1, e =>
      let previous := representativeRounds a n (e / 2)
      let square := Crypto.X25519.Mul.reduceProduct (previous * previous)
      if e % 2 = 1 then Crypto.X25519.Mul.reduceProduct (square * a) else square

def representative (a : FieldElement) : Nat :=
  representativeRounds (ofLE a) 255 exponent

theorem representativeRounds_mod (a n e : Nat) :
    representativeRounds a n e ≡ powerRounds a n e [MOD modulus] := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih =>
    have previous := ih (e / 2)
    have square : Crypto.X25519.Mul.reduceProduct
        (representativeRounds a n (e / 2) * representativeRounds a n (e / 2)) ≡
        (powerRounds a n (e / 2) * powerRounds a n (e / 2)) % modulus [MOD modulus] :=
      (Crypto.X25519.Mul.reduction_residue _).trans
        ((previous.mul previous).trans (modReduce _).symm)
    simp only [representativeRounds, powerRounds]
    split
    · exact (Crypto.X25519.Mul.reduction_residue _).trans
        ((square.mul (Nat.ModEq.refl _)).trans (modReduce _).symm)
    · exact square

theorem representativeRounds_bound {a : Nat} (fit : a < Crypto.X25519.Add.wordBound)
    (n e : Nat) : representativeRounds a n e < Crypto.X25519.Add.wordBound := by
  induction n generalizing e with
  | zero =>
    change 1 < Crypto.X25519.Add.wordBound
    decide +kernel
  | succ n ih =>
    have previous := ih (e / 2)
    have square := Crypto.X25519.Mul.reduction_bound (Nat.mul_lt_mul_of_lt_of_lt previous previous)
    simp only [representativeRounds]
    split
    · exact Crypto.X25519.Mul.reduction_bound (Nat.mul_lt_mul_of_lt_of_lt square fit)
    · exact square

theorem representative_bound (a : FieldElement) : representative a < Crypto.X25519.Add.wordBound :=
  representativeRounds_bound (EthLib.Base.ByteOrder.ofLE_lt a) _ _

theorem representative_mod (a : FieldElement) : representative a % modulus = inverseReference a :=
  (representativeRounds_mod (ofLE a) 255 exponent).trans (inverseReference_rounds a)

private theorem powModFuel_correct (b m fuel e : Nat) (fits : e < 2 ^ fuel) :
    Nat.powModFuel b m fuel e = b ^ e % m := by
  induction fuel generalizing e with
  | zero =>
    have zero : e = 0 := by simpa using fits
    subst e
    rfl
  | succ fuel ih =>
    have halfFits : e / 2 < 2 ^ fuel := by
      rw [Nat.pow_succ] at fits
      omega
    simp only [Nat.powModFuel, ih (e / 2) halfFits]
    have sq : (b ^ (e / 2) % m * (b ^ (e / 2) % m)) % m = b ^ (2 * (e / 2)) % m := by
      rw [← Nat.mul_mod, Nat.mul_comm 2, Nat.pow_mul, Nat.pow_succ, Nat.pow_one]
    rw [sq]
    split
    · next even =>
      exact congrArg (fun index : Nat => b ^ index % m) (by omega)
    · next odd =>
      calc
        b * (b ^ (2 * (e / 2)) % m) % m = b * b ^ (2 * (e / 2)) % m := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        _ = b ^ e % m := by
          rw [← pow_succ']
          exact congrArg (fun index : Nat => b ^ index % m) (by omega)

private theorem powMod_correct (b e m : Nat) : Nat.powMod b e m = b ^ e % m :=
  powModFuel_correct b m _ e (by
    by_cases e0 : e = 0
    · subst e; decide
    · exact (Nat.log2_lt e0).mp (Nat.lt_succ_self _))

open Crypto.X25519.Mul.Standard (fieldValue)

def reference (a : FieldElement) : EthLib.Cryptography.X25519.Fp :=
  Fin.ofNat EthLib.Cryptography.X25519.modulus
    (Nat.powMod (fieldValue a).val exponent EthLib.Cryptography.X25519.modulus)

theorem reference_val (a : FieldElement) : (reference a).val = inverseReference a := by
  change Nat.powMod (ofLE a % modulus) exponent modulus % modulus = _
  rw [powMod_correct, Nat.mod_mod, ← Nat.pow_mod]
  rfl

theorem representsInverse_iff_fieldValue (a out : FieldElement) :
    RepresentsInverse a out ↔ fieldValue out = reference a := by
  rw [Fin.ext_iff, reference_val]
  rfl

/-- This is the affine encoding in the pinned EthLib X25519 function after the final swap. -/
theorem ladder_affine (s : EthLib.Cryptography.X25519.LadderState) (a : FieldElement)
    (input : fieldValue a = s.z2) :
    EthLib.Cryptography.X25519.encodeUCoordinate (s.x2 * reference a) =
      EthLib.Cryptography.X25519.encodeUCoordinate
        (Fin.ofNat EthLib.Cryptography.X25519.modulus
          (s.x2.val * Nat.powMod s.z2.val exponent EthLib.Cryptography.X25519.modulus)) := by
  apply congrArg EthLib.Cryptography.X25519.encodeUCoordinate
  apply Fin.ext
  change (s.x2.val * (Nat.powMod (fieldValue a).val exponent modulus % modulus)) % modulus = _
  rw [input, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rfl


def resultBytes (a : FieldElement) : FieldElement :=
  EthLib.Base.ByteOrder.toLE 32 (representative a)

theorem resultBytes_value (a : FieldElement) : ofLE (resultBytes a) = representative a := by
  rw [resultBytes, EthLib.Base.ByteOrder.ofLE_toLE, Nat.mod_eq_of_lt (representative_bound a)]

theorem resultBytes_field (a : FieldElement) : fieldValue (resultBytes a) = reference a := by
  apply (representsInverse_iff_fieldValue _ _).mp
  unfold RepresentsInverse
  rw [resultBytes_value, representative_mod]

/-- Using this exact representative in the affine multiplication recovers the pinned EthLib result. -/
theorem x25519_affine (scalar u : EthLib.Cryptography.X25519.Key) :
    let s := EthLib.Cryptography.X25519.ladder
      (EthLib.Cryptography.X25519.decodeScalar scalar) (EthLib.Cryptography.X25519.decodeUCoordinate u)
    let swapped := EthLib.Cryptography.X25519.conditionalSwap s.swap s
    let input := EthLib.Base.ByteOrder.toLE 32 swapped.z2.val
    EthLib.Cryptography.X25519.encodeUCoordinate (swapped.x2 * fieldValue (resultBytes input)) =
      EthLib.Cryptography.X25519.x25519 scalar u := by
  dsimp only
  rw [resultBytes_field]
  apply ladder_affine
  let s := EthLib.Cryptography.X25519.ladder
    (EthLib.Cryptography.X25519.decodeScalar scalar) (EthLib.Cryptography.X25519.decodeUCoordinate u)
  let z := (EthLib.Cryptography.X25519.conditionalSwap s.swap s).z2
  have primeBound : z.val < modulus := z.isLt
  have wordBound : z.val < 256 ^ 32 :=
    Nat.lt_trans primeBound (by decide +kernel)
  apply Fin.ext
  change ofLE (EthLib.Base.ByteOrder.toLE 32 z.val) % modulus = z.val
  rw [EthLib.Base.ByteOrder.ofLE_toLE, Nat.mod_eq_of_lt wordBound, Nat.mod_eq_of_lt primeBound]

/-- The outputs furnished by the actual multiplication calls in one inversion.
Each application uses the checked field-product relation, so non-canonical
32-byte representatives can flow through consecutive calls. -/
inductive ProductChain (input : FieldElement) : Nat → Nat → FieldElement → Prop
  | initial {e out} (one : ofLE out = 1) : ProductChain input 0 e out
  | square {n e state out} (acc : ProductChain input n (e / 2) state)
      (even : e % 2 = 0) (product : Crypto.X25519.Mul.RepresentsProduct state state out) :
      ProductChain input (n + 1) e out
  | squareMultiply {n e state squared out} (acc : ProductChain input n (e / 2) state)
      (odd : e % 2 = 1) (first : Crypto.X25519.Mul.RepresentsProduct state state squared)
      (second : Crypto.X25519.Mul.RepresentsProduct squared input out) :
      ProductChain input (n + 1) e out

private theorem RepresentsProduct.congruent {a b out : FieldElement}
    (h : Crypto.X25519.Mul.RepresentsProduct a b out) : ofLE out ≡ ofLE a * ofLE b [MOD modulus] :=
  h

theorem ProductChain.value {a n e out} (h : ProductChain a n e out) :
    ofLE out ≡ powerRounds (ofLE a) n e [MOD modulus] := by
  induction h with
  | initial one =>
    rw [one, powerRounds]
  | square acc even product previous =>
    rw [powerRounds, if_neg (by omega)]
    exact (RepresentsProduct.congruent product).trans
      ((previous.mul previous).trans (modReduce _).symm)
  | squareMultiply acc odd first second previous =>
    rw [powerRounds, if_pos odd]
    have squared := (RepresentsProduct.congruent first).trans
      ((previous.mul previous).trans (modReduce _).symm)
    exact (RepresentsProduct.congruent second).trans
      ((squared.mul (Nat.ModEq.refl _)).trans (modReduce _).symm)

theorem ProductChain.correct {a out} (h : ProductChain a 255 exponent out) :
    RepresentsInverse a out :=
  h.value.trans (inverseReference_rounds a)

def exponentWord (index : Nat) : BitVec 64 :=
  match index with
  | 0 => 0xffffffffffffffeb
  | 1 => 0xffffffffffffffff
  | 2 => 0xffffffffffffffff
  | _ => 0x7fffffffffffffff

theorem exponentWord_extract (index : Nat) (range : index < 4) :
    (exponentWord index).toNat = (exponent / 2 ^ (64 * index)) % 2 ^ 64 := by
  interval_cases index <;> decide +kernel

theorem exponentBit (index : Nat) (range : index < 255) :
    (exponentWord (index / 64)).getLsbD (index % 64) = exponent.testBit index := by
  have limb : index / 64 < 4 := by omega
  unfold BitVec.getLsbD
  rw [exponentWord_extract _ limb, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  have within : index % 64 < 64 := Nat.mod_lt _ (by decide)
  have parts : index % 64 + 64 * (index / 64) = index := Nat.mod_add_div _ _
  simp [within, parts]

def multiplyRounds : List Nat :=
  (List.range 255).reverse.filter (exponent.testBit ·)

set_option maxRecDepth 8192 in
theorem multiplyRounds_count : multiplyRounds.length = 253 := by decide +kernel

end Crypto.X25519.Invert
