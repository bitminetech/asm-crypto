import Proofs.BlsFastAggregateVerifyCached.Cache
import Proofs.BlsAggregateKeys.Agreement

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached

open Crypto.BlsAggregateKeys (loop Sum)
open Crypto.BlsG2Uncompress (Input)
open EthLib.Cryptography.Bls (Fp G1)
open EthLib.Cryptography.Bls.Signatures (fastAggregateVerify)

def aggregate (keys : KeyTable) (count : Nat) (p : G1 Fp) (n : Nat) (indices : List Nat) : Option (G1 Fp) :=
  if indices.all (fun i => decide (i < count)) then (loop p n (indices.map keys)).toOption else none

variable {keys : KeyTable} {count i : Nat} {tail : List Nat} {p q : G1 Fp}

theorem empty (keys : KeyTable) (count : Nat) (p : G1 Fp) (n : Nat) :
    aggregate keys count p n [] = some p := rfl

theorem outside (bad : ¬i < count) (keys : KeyTable) (p : G1 Fp) (n : Nat) (tail : List Nat) :
    aggregate keys count p n (i :: tail) = none := by simp [aggregate,bad]

theorem rejected (bad : (G1.keyValidatePoint (keys i)).toOption = none)
    (count : Nat) (p : G1 Fp) (n : Nat) (tail : List Nat) :
    aggregate keys count p n (i :: tail) = none := by
  cases e : G1.keyValidatePoint (keys i) with
  | ok => rw [e] at bad; cases bad
  | error => simp [aggregate,loop,e,Except.toOption]

theorem accepted (bound : i < count) (ok : G1.keyValidatePoint (keys i) = .ok q)
    (p : G1 Fp) (n : Nat) (tail : List Nat) :
    aggregate keys count p n (i :: tail) = aggregate keys count (p.add q) (n+1) tail := by
  simp [aggregate,bound,loop,ok]

theorem sum (ok : aggregate keys count G1.zero 0 (i :: tail) = some p) :
    BlsAggregateKeys.reference ((i :: tail).map keys) = .ok p := by
  rw [List.map_cons,BlsAggregateKeys.reference_cons]
  unfold aggregate at ok
  rw [List.map_cons] at ok
  split at ok
  · cases h : loop G1.zero 0 (keys i :: tail.map keys) <;> rw [h] at ok
    · cases ok
    · cases ok; rfl
  · cases ok

theorem no_indices (keys : KeyTable) (count : Nat) (msg : ByteArray) (sig : Input) :
    reference keys [] count msg sig = false := rfl

theorem nonempty (keys : KeyTable) (count i : Nat) (tail : List Nat) (msg : ByteArray) (sig : Input) :
    reference keys (i :: tail) count msg sig =
      match aggregate keys count G1.zero 0 (i :: tail) with
      | none => false
      | some q => BlsCoreVerify.reference (G1.compress q) msg sig := by
  unfold reference aggregate
  split
  · have eq := BlsAggregateKeys.reference_cons (keys i) (tail.map keys)
    unfold BlsAggregateKeys.reference at eq
    rw [fastAggregateVerify,List.map_cons,eq]
    cases loop G1.zero 0 (keys i :: tail.map keys) <;> rfl
  · rfl

#print axioms empty
#print axioms outside
#print axioms rejected
#print axioms accepted
#print axioms sum
#print axioms no_indices
#print axioms nonempty

end Crypto.BlsFastAggregateVerifyCached
