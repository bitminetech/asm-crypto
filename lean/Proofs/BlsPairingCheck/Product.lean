import Reference.BlsPairingCheck
import Proofs.BlsFinalExponentiation.Field

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsPairingCheck

open EthLib.Cryptography.Bls (Fp Fp2 Fp12 G1 G2 blsX millerLoop pairFactor pairingCheck finalExponentiation)

/-- Factor contributed by a non-infinite pair after the two affine calls. -/
structure Prepared (x : Pair) (y : BlsMillerLoop.Pair) : Prop where
  finite : x.skip = false
  left : y.p.decode = x.decode.1.toAffine
  right : y.q.decode = x.decode.2.toAffine

def factors (xs : List Pair) : List Fp12 := (xs.map Pair.decode).filterMap pairFactor

def accumulate (a : Fp12) (xs : List Pair) := (factors xs).foldl (· * ·) a

def flush (a : Fp12) (ys : List BlsMillerLoop.Pair) : Fp12 :=
  a * (BlsMillerLoop.reference ys).conjugate

variable {x : Pair} {y : BlsMillerLoop.Pair}

theorem Prepared.factor (h : Prepared x y) : pairFactor x.decode = some y.value.conjugate := by
  have finite := h.finite
  unfold Pair.skip at finite
  simp only [pairFactor,finite,Bool.false_eq_true,if_false,BlsMillerLoop.Pair.value,h.left,h.right]

theorem omitted (h : x.skip = true) : pairFactor x.decode = none := by
  unfold Pair.skip at h
  simp only [pairFactor,h,if_true]

theorem empty (a : Fp12) : flush a [] = a := by
  rw [flush,BlsMillerLoop.reference,Fp12.one_eq_one,Fp12.conjugate_eq_pow,one_pow,mul_one]

theorem combine (ys : List BlsMillerLoop.Pair) (y : BlsMillerLoop.Pair) :
    BlsMillerLoop.reference (ys ++ [y]) = BlsMillerLoop.reference ys * y.value := by
  induction ys with
  | nil => simp [BlsMillerLoop.reference,Fp12.one_eq_one]
  | cons z zs ih =>
    rw [List.cons_append,BlsMillerLoop.reference,ih,BlsMillerLoop.reference,mul_assoc]

theorem insert (a : Fp12) (ys : List BlsMillerLoop.Pair) (y : BlsMillerLoop.Pair) :
    flush a (ys ++ [y]) = flush a ys * y.value.conjugate := by
  simp only [flush,combine,Fp12.conjugate_eq_pow,mul_pow,mul_assoc]

theorem skip (a : Fp12) (xs : List Pair) (h : x.skip = true) :
    accumulate a (x :: xs) = accumulate a xs := by
  simp only [accumulate,factors,List.map_cons,List.filterMap_cons,omitted h]

theorem Prepared.include_pair (h : Prepared x y) (a : Fp12) (xs : List Pair)
    (ys : List BlsMillerLoop.Pair) :
    accumulate (flush a ys) (x :: xs) = accumulate (flush a (ys ++ [y])) xs := by
  simp only [accumulate,factors,List.map_cons,List.filterMap_cons,h.factor,List.foldl_cons,insert]

theorem final (xs : List Pair) : reference xs = (finalExponentiation (accumulate Fp12.one xs)).isOne := by
  simp only [reference,pairingCheck,List.filterMap_toArray,List.foldl_toArray,accumulate,factors]

#print axioms Prepared.factor
#print axioms omitted
#print axioms empty
#print axioms combine
#print axioms insert
#print axioms skip
#print axioms Prepared.include_pair
#print axioms final

end Crypto.BlsPairingCheck
