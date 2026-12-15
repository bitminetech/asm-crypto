import Proofs.Secp256k1LiftX.Arithmetic
import Proofs.Secp256k1LiftX.Decode

namespace Crypto.Secp256k1.LiftX

open EthLib.Cryptography.Secp256k1 (Fp Point)
open EthLib.Base.ByteOrder (toLE)
open Crypto.P256.ModMul (radix referenceValue)

set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

abbrev prime := Fp.modulus

def xMont (n : Nat) := referenceValue prime n (radix ^ 2 % prime)
def square (x : Nat) := referenceValue prime x x
def cube (n : Nat) := referenceValue prime (square (xMont n)) (xMont n)
def rhsMont (n : Nat) := (cube n + montgomery 7) % prime
def yMont (n : Nat) := Crypto.P256.ModPow.referenceValue prime (rhsMont n) exponent
def yOrdinary (n : Nat) := referenceValue prime (yMont n) 1
def negative (y : Nat) := (0 + prime - y) % prime

def output (x y : Nat) : Vector UInt8 96 :=
  toLE 32 x ++ toLE 32 y ++ toLE 32 (montgomery 1)

def matching (tag : UInt8) (y : Nat) : Bool := decide (y % 2 = tag.toNat % 2)
def chosen (tag : UInt8) (n : Nat) : Nat :=
  if matching tag (yOrdinary n) then yMont n else negative (yMont n)

def evaluate (tag : UInt8) (n : Nat) : Option (Vector UInt8 96) :=
  if (tag = 2 ∨ tag = 3) ∧ n < prime ∧ square (yMont n) = rhsMont n then
    some (output (xMont n) (chosen tag n))
  else none

theorem xMont_eq (x : Fp) : xMont x.val = enc x := montgomery_encode _

theorem rhs_eq_enc (x : Fp) : rhsMont x.val = enc (rhs x) := by
  unfold rhsMont cube square rhs
  rw [xMont_eq, enc_mul, enc_mul]
  exact enc_add _ 7

theorem yMont_eq (x : Fp) : yMont x.val = enc (candidateY x) := by
  unfold yMont candidateY
  rw [rhs_eq_enc,enc_pow]

theorem square_eq (x : Fp) :
    square (yMont x.val) = rhsMont x.val ↔ candidateY x * candidateY x = rhs x := by
  unfold square
  rw [yMont_eq,enc_mul,rhs_eq_enc,enc_injective]

private theorem matching_eq (tag : UInt8) (y : Nat) (h : tag = 2 ∨ tag = 3) :
    matching tag y = true ↔ decide (y % 2 = 1) = decide (tag = 3) := by
  rcases h with rfl | rfl
  · change decide (y % 2 = 0) = true ↔ decide (y % 2 = 1) = false
    simp only [decide_eq_true_eq,decide_eq_false_iff_not]
    omega
  · rfl

theorem chosen_eq (x : Fp) (tag : UInt8) (h : tag = 2 ∨ tag = 3) :
    chosen tag x.val = enc (chooseRoot (candidateY x) (decide (tag = 3))) := by
  unfold chosen yOrdinary chooseRoot
  rw [yMont_eq,enc_decode]
  simp only [matching_eq tag _ h]
  split
  · rfl
  · exact enc_neg _

def encodePeer (q : Option Point) : Option (Vector UInt8 96) :=
  match q with
  | some (.affine x y) => some (PointAdd.encode (project x y))
  | _ => none

private theorem encoded (x y : Fp) :
    encodePeer (some (.affine x y)) = some (output (enc x) (enc y)) := by
  simp only [encodePeer,PointAdd.encode,project,scaled_eq,enc,output]

private theorem eval_valid (x : Fp) (tag : UInt8) (h : tag = 2 ∨ tag = 3) :
    encodePeer (recover x (decide (tag = 3))) = evaluate tag x.val := by
  unfold evaluate recover
  simp only [h,show x.val < prime from x.isLt,true_and,square_eq]
  split
  · rw [xMont_eq,chosen_eq x tag h,encoded]
  · rfl

theorem scheduled_reference (v : Vector UInt8 33) :
    reference v = evaluate v[0] (xValue v) := by
  have lift_eq : reference v = encodePeer (peer v) := by
    unfold reference lift
    cases peer v with
    | none => rfl
    | some p => cases p <;> rfl
  rw [lift_eq,peer_eq]
  unfold parsed
  by_cases hx : xValue v < Fp.modulus
  · rw [dif_pos hx]
    by_cases h2 : v[0] = 2
    · rw [if_pos h2,h2]
      exact eval_valid ⟨_,hx⟩ 2 (.inl rfl)
    rw [if_neg h2]
    by_cases h3 : v[0] = 3
    · rw [if_pos h3,h3]
      exact eval_valid ⟨_,hx⟩ 3 (.inr rfl)
    rw [if_neg h3,evaluate,if_neg (fun h => h.1.elim h2 h3)]
    rfl
  · rw [dif_neg hx,evaluate,if_neg (fun h => hx h.2.1)]
    rfl

end Crypto.Secp256k1.LiftX
