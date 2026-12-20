import Proofs.BlsFastAggregateVerifyCached.Rejected

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached

theorem validation_ok (keys : KeyTable) (i : Nat) :
    BlsKeyValidatePoint.status (keys i) = 0#64 ↔ keyRejected keys i = false := by
  unfold BlsKeyValidatePoint.status BlsKeyValidatePoint.reference keyRejected
  cases EthLib.Cryptography.Bls.G1.keyValidatePoint (keys i) <;> simp [Except.toOption]

#print axioms validation_ok

end Crypto.BlsFastAggregateVerifyCached
