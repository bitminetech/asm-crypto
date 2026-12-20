import Proofs.KzgVerifyBlobKzgProof.Answer

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyBlobKzgProof

inductive Route where
  | accepted | tooSmall | commitment | proof

def Route.toNat : Route → Nat
  | .accepted => 0
  | .tooSmall => 1
  | .commitment => 13
  | .proof => 14

theorem Route.value (r : Route) : r.toNat < 16 := by
  cases r <;> decide +kernel

#print axioms Route.value

end Crypto.Kzg.VerifyBlobKzgProof
