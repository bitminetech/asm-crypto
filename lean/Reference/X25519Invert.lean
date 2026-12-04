import Reference.X25519Mul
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
