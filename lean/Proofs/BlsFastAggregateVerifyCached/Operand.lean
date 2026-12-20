import Proofs.BlsFastAggregateVerifyCached.Memory
import Proofs.BlsFastAggregateVerifyCached.Rejected

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached

open EthLib.Cryptography.Bls (G1 Fp)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1Uncompress (encodePoint)

theorem Table.Encoding.affine {t : Table} {m : Arm64.Memory} {c : Cache}
    {keys : KeyTable} {i : Nat} {q : G1 Fp}
    (e : t.Encoding keys (updated keys c i) m) (v : ValidCache t.count c)
    (ok : i < t.count) (accepted : G1.keyValidatePoint (keys i) = .ok q) :
    (readWords m ((t.slot i).base + 56#64)).bytes = (encodePoint q).x ∧
    (readWords m ((t.slot i).base + 104#64)).bytes = (encodePoint q).y := by
  have bytes := (e.slot i ok).trans (entry_ok v ok accepted)
  change (t.entryAt m i).x = _ ∧ (t.entryAt m i).y = _
  rw [bytes]
  exact ⟨rfl,rfl⟩

#print axioms Table.Encoding.affine

end Crypto.BlsFastAggregateVerifyCached
