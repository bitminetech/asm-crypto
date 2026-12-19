import Proofs.BlsMillerLoop.Row

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsMillerLoop

open EthLib.Cryptography.Bls (Fp Fp2 Fp12 G2 blsX millerLoop millerSteps)
open Crypto.BlsMiller (G1Xy G2Xy Step)

def product (g : Row → Fp12) : List Row → Fp12
  | [] => 1
  | r :: rs => g r * product g rs

def remaining (i : Nat) (rs : List Row) (f : Fp12) :=
  f ^ (2 ^ i : Nat) * product (fun r => finish i r 1) rs

theorem scale (i : Nat) (r : Row) (a b : Fp12) :
    finish i r (a * b) = a ^ (2 ^ i : Nat) * finish i r b := by
  induction i generalizing r a b with
  | zero => simp only [finish_zero,pow_zero,pow_one]
  | succ i ih =>
    rw [finish_succ,finish_succ,Fp12.square_eq,Fp12.square_eq,mul_mul_mul_comm a b,
      mul_assoc,ih,← pow_two,← pow_mul,pow_succ']

theorem remaining_zero (rs : List Row) (f : Fp12) : remaining 0 rs f = f := by
  have eq : product (fun r => finish 0 r 1) rs = 1 := by
    induction rs with
    | nil => rfl
    | cons r rs ih => rw [product,finish_zero,ih,mul_one]
  rw [remaining,eq,pow_zero,pow_one,mul_one]

theorem start_value (xs : List Pair) : remaining 63 (xs.map init) Fp12.one = reference xs := by
  simp only [remaining,Fp12.one_eq_one,one_pow,one_mul]
  induction xs with
  | nil => exact Fp12.one_eq_one.symm
  | cons x xs ih =>
    rw [List.map_cons,product,ih,reference]
    exact congrArg (· * reference xs) (by rw [← Fp12.one_eq_one,initial])

theorem round_factor (i : Nat) (rs : List Row) :
    product (fun r => finish (i+1) r 1) rs =
      (product (factor i) rs) ^ (2 ^ i : Nat) * product (fun r => finish i r 1) (rs.map (next i)) := by
  induction rs with
  | nil => rw [List.map_nil,product,product,product,one_pow,one_mul]
  | cons r rs ih =>
    have head : finish (i+1) r 1 = factor i r ^ (2 ^ i : Nat) * finish i (next i r) 1 := by
      rw [finish_succ,Fp12.square_eq,one_mul,one_mul,← scale,mul_one]
    rw [List.map_cons,product,head,ih,product,product,mul_pow,mul_mul_mul_comm]

theorem remaining_succ (i : Nat) (rs : List Row) (f : Fp12) :
    remaining (i+1) rs f = remaining i (rs.map (next i)) (f.square * product (factor i) rs) := by
  rw [remaining,remaining,round_factor,Fp12.square_eq,← pow_two,mul_pow,← pow_mul,pow_succ',mul_assoc]

#print axioms scale
#print axioms remaining_zero
#print axioms start_value
#print axioms round_factor
#print axioms remaining_succ

end Crypto.BlsMillerLoop
