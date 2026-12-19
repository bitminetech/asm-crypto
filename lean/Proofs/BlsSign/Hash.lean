import Reference.BlsSign
import Proofs.BlsHashToG2Point.Plan
import Proofs.BlsHashToG2.Affine

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign

open EthLib.Cryptography.Bls (G1 G2 Fp2)
open EthLib.Cryptography.Bls.HashToCurve (simpleSwu)
open Crypto.BlsHashToG2Point
open Crypto.BlsG2Mul (Valid two_ne)

theorem cleared_valid {u v : Fp2} {a b : Fp2 × Fp2}
    (first : simpleSwu u = .ok a) (second : simpleSwu v = .ok b) :
    Valid (EthLib.Cryptography.Bls.HashToCurve.clearCofactor (sum a b)) := by
  have valid : Valid (sum a b) :=
    G1.Law.valid_add Fp2.embedding BlsG2Mul.twist two_ne
      (iso_valid a.1 a.2 (source_curve u a.1 a.2 first))
      (iso_valid b.1 b.2 (source_curve v b.1 b.2 second))
  exact (BlsClearCofactor.related (sum a b) valid).right

theorem map_valid {u v : Fp2} {q : G2} (ok : mapPair u v = .ok q) : Valid q := by
  cases first : simpleSwu u with
  | error e => rw [first_miss _ _ e first] at ok; contradiction
  | ok a =>
    cases second : simpleSwu v with
    | error e => rw [second_miss _ _ _ e first second] at ok; contradiction
    | ok b =>
      have eq := Except.ok.inj (ok.symm.trans (mapped u v a b first second).1)
      exact eq.symm ▸ cleared_valid first second

theorem hash_valid {msg dst : ByteArray} {q : G2}
    (h : BlsHashToG2Point.reference msg dst = .ok q) : Valid q := by
  rw [reference_pair] at h
  exact map_valid (u := parameter (uniform msg dst) 0) (v := parameter (uniform msg dst) 1) h

#print axioms cleared_valid
#print axioms map_valid
#print axioms hash_valid

end Crypto.BlsSign
