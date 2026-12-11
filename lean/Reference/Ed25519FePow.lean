import Reference.X25519Invert
import Reference.Ed25519FeMulRFC
import EthLib.Base.Proofs.ByteOrder

namespace Crypto.Ed25519.FePow

open Crypto.X25519.Add (FieldElement modulus)
open Crypto.X25519.Invert (ProductChain powerRounds powerRounds_correct)
open EthLib.Base.ByteOrder (ofLE toLE)

def reference (input publicExponent : FieldElement) : Nat :=
  ofLE input ^ ofLE publicExponent % Crypto.Ed25519.FeMul.rfcPrime

def RepresentsPower (input publicExponent out : FieldElement) : Prop :=
  ofLE out % Crypto.Ed25519.FeMul.rfcPrime = reference input publicExponent

theorem rounds_match (input publicExponent : FieldElement) (fits : ofLE publicExponent < 2 ^ 255) :
    powerRounds (ofLE input) 255 (ofLE publicExponent) % modulus = reference input publicExponent :=
  powerRounds_correct _ _ _ fits

theorem chain_matches {input publicExponent out : FieldElement} (fits : ofLE publicExponent < 2 ^ 255)
    (chain : ProductChain input 255 (ofLE publicExponent) out) : RepresentsPower input publicExponent out :=
  chain.value.trans (rounds_match input publicExponent fits)

/-- Folded 32-byte result of the left-to-right square-and-multiply algorithm. -/
def foldedRounds (input : FieldElement) : Nat → Nat → FieldElement
  | 0, _ => toLE 32 1
  | n + 1, e =>
    let acc := foldedRounds input n (e / 2)
    let squared := Crypto.Ed25519.FeMul.reference acc acc
    if e % 2 = 1 then Crypto.Ed25519.FeMul.reference squared input else squared

theorem foldedRounds_chain (input : FieldElement) (n e : Nat) :
    ProductChain input n e (foldedRounds input n e) := by
  induction n generalizing e with
  | zero =>
    apply ProductChain.initial
    simp [foldedRounds, EthLib.Base.ByteOrder.ofLE_toLE]
  | succ n ih =>
    rw [foldedRounds]
    by_cases odd : e % 2 = 1
    · rw [if_pos odd]
      exact .squareMultiply (ih _) odd (Crypto.Ed25519.FeMul.reference_rfc _ _)
        (Crypto.Ed25519.FeMul.reference_rfc _ _)
    · rw [if_neg odd]
      exact .square (ih _) (by omega) (Crypto.Ed25519.FeMul.reference_rfc _ _)

def foldedReference (input publicExponent : FieldElement) : FieldElement :=
  foldedRounds input 255 (ofLE publicExponent)

theorem foldedReference_rfc (input publicExponent : FieldElement)
    (fits : ofLE publicExponent < 2 ^ 255) :
    RepresentsPower input publicExponent (foldedReference input publicExponent) :=
  chain_matches fits (foldedRounds_chain input 255 (ofLE publicExponent))

def exponentPrefix (e i : Nat) : Nat := e / 2 ^ (255 - i)

theorem exponentPrefix_parent (e i : Nat) (bound : i < 255) :
    exponentPrefix e i = exponentPrefix e (i + 1) / 2 := by
  unfold exponentPrefix
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
  congr 2
  omega

theorem exponentPrefix_bit (e i : Nat) :
    e.testBit (254 - i) = decide (exponentPrefix e (i + 1) % 2 = 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  unfold exponentPrefix
  rw [show 255 - (i + 1) = 254 - i by omega]

def exponentWord (e i : Nat) : BitVec 64 := BitVec.ofNat 64 (e / 2 ^ (64 * i))

theorem exponentBit (e index : Nat) :
    (exponentWord e (index / 64)).getLsbD (index % 64) = e.testBit index := by
  unfold exponentWord BitVec.getLsbD
  rw [BitVec.toNat_ofNat, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  have within : index % 64 < 64 := Nat.mod_lt _ (by decide)
  have parts : index % 64 + 64 * (index / 64) = index := Nat.mod_add_div _ _
  simp [within, parts]

theorem short_prefixes (e : Nat) :
    exponentPrefix e 255 = e ∧ (e < 2 ^ 255 → exponentPrefix e 0 = 0) := by
  constructor
  · simp [exponentPrefix]
  · exact fun fit => Nat.div_eq_of_lt fit

end Crypto.Ed25519.FePow
