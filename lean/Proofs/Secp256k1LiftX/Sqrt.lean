import Reference.Secp256k1LiftX
import Proofs.Secp256k1PublicKey.FieldView
import EthLib.Cryptography.Proofs.Secp256k1.Montgomery

namespace Crypto.Secp256k1.LiftX

open EthLib.Cryptography.Secp256k1 (Fp Montgomery)
open EthLib.Cryptography.Secp256k1.Montgomery
open Crypto.Secp256k1.PublicKey (K)

set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

def exponent : Nat := (Fp.modulus + 1) / 4

attribute [local irreducible] square

private def power (x : K) (e : Nat) (a : Montgomery) : Prop :=
  Fp.toZMod (toFin a) = x ^ e

private theorem sqZero (a : Montgomery) : squareTimes 0 a = a := by
  unfold squareTimes
  rw [repeatWords]

private def iterate (step : Montgomery → Montgomery) (n : Nat) (a : Montgomery) :=
  repeatWords step n a.raw.w0 a.raw.w1 a.raw.w2 a.raw.w3 a.lt

private theorem iterate_succ (step : Montgomery → Montgomery) (n : Nat) (a : Montgomery) :
    iterate step (n+1) a = iterate step n (step a) := by
  unfold iterate
  rw [repeatWords]

private theorem sqSucc (n : Nat) (a : Montgomery) :
    squareTimes (n+1) a = squareTimes n (square a) := iterate_succ square n a

attribute [local irreducible] squareTimes

private theorem squares {x : K} {e : Nat} {a : Montgomery}
    (n : Nat) (h : power x e a) : power x (e * 2^n) (squareTimes n a) := by
  induction n generalizing a e with
  | zero =>
    rw [pow_zero,mul_one,sqZero]
    exact h
  | succ n ih =>
    have next : power x (e * 2) (square a) := by
      unfold power at *
      rw [toFin_square,map_mul,h,pow_mul,pow_two]
    rw [pow_succ',← mul_assoc,sqSucc]
    exact ih next

private theorem extend {x : K} {e f : Nat} {a b : Montgomery}
    (n : Nat) (h : power x e a) (g : power x f b) :
    power x (e * 2^n + f) (squareTimes n a * b) := by
  unfold power
  rw [toFin_mul,map_mul,pow_add]
  exact congrArg₂ (· * ·) (squares n h) g

theorem candidate (a : Fp) : toFin (sqrtCandidate (ofFin a)) = a.pow exponent := by
  have h : power (Fp.toZMod a) 1 (ofFin a) := by simp [power]
  have x2 := extend 1 h h
  have x3 := extend 1 x2 h
  have x6 := extend 3 x3 x3
  have x9 := extend 3 x6 x3
  have x11 := extend 2 x9 x2
  have x22 := extend 11 x11 x11
  have x44 := extend 22 x22 x22
  have x88 := extend 44 x44 x44
  have x176 := extend 88 x88 x88
  have x220 := extend 44 x176 x44
  have x223 := extend 3 x220 x3
  have x246 := extend 23 x223 x22
  have x252 := extend 6 x246 x2
  apply Fp.toZMod.injective
  rw [Fp.toZMod_pow a exponent (by decide +kernel)]
  have last := squares 2 x252
  unfold power at last
  unfold sqrtCandidate
  exact last

theorem root (a : Fp) :
    Fp.sqrt a = if a.pow exponent * a.pow exponent = a then some (a.pow exponent) else none := by
  unfold Fp.sqrt EthLib.Cryptography.Secp256k1.Montgomery.sqrt
  dsimp only
  have eq : square (sqrtCandidate (ofFin a)) = ofFin a ↔ a.pow exponent * a.pow exponent = a := by
    refine toFin_injective.eq_iff.symm.trans ?_
    rw [toFin_square,toFin_ofFin,candidate]
  by_cases h : square (sqrtCandidate (ofFin a)) = ofFin a
  · rw [if_pos h,if_pos (eq.mp h),Option.map_some,candidate]
  · rw [if_neg h,if_neg (mt eq.mpr h),Option.map_none]

end Crypto.Secp256k1.LiftX
