import Proofs.BlsFastAggregateVerifyCached.Walk

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached

open EthLib.Cryptography.Bls (G1 Fp)
open Crypto.BlsKeyCacheFill (Entry checked)
variable {keys : KeyTable} {count i : Nat} {c : Cache}

def keyRejected (keys : KeyTable) (i : Nat) : Bool :=
  match G1.keyValidatePoint (keys i) with
  | .ok _ => false
  | .error _ => true

theorem updated_rejected (v : ValidCache count c) (ok : i < count) (keys : KeyTable) :
    (updated keys c i i).status = 2#64 ↔ keyRejected keys i = true := by
  unfold keyRejected
  cases e : G1.keyValidatePoint (keys i) with
  | ok q => rw [entry_ok v ok e];simp
  | error err => rw [entry_bad v ok e];simp

theorem hit_rejected (v : ValidCache count c) (ok : i < count) (used : (c i).hit (keys i)) :
    (c i).status = 2#64 ↔ keyRejected keys i = true := by
  have h := updated_rejected v ok keys
  rw [updated_hit used] at h
  exact h

#print axioms updated_rejected
#print axioms hit_rejected

end Crypto.BlsFastAggregateVerifyCached
