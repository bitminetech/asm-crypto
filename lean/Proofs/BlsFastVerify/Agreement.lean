import Reference.BlsFastVerify
import Proofs.BlsG1Mul.Representation

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Crypto.BlsFastVerify

open Crypto.BlsAggregateKeys (Keys)
open Crypto.BlsG2Uncompress (Input)
open Crypto.BlsG1Double (pointValue coordinates readPoint decode)
open EthLib.Cryptography.Bls (G1 Fp)

theorem accepted (ks : Keys) (ok : BlsAggregateKeys.status ks = 0#64) :
    ∃ p, BlsAggregateKeys.reference ks = .ok p := by
  unfold BlsAggregateKeys.status at ok
  cases h : BlsAggregateKeys.reference ks with
  | ok p => exact ⟨p,rfl⟩
  | error e => rw [h] at ok; cases e <;> simp at ok

theorem rejected (ks : Keys) (msg : ByteArray) (sig : Input)
    (bad : BlsAggregateKeys.status ks ≠ 0#64) : verdict ks msg sig = 0#64 := by
  unfold BlsAggregateKeys.status at bad
  unfold verdict reference EthLib.Cryptography.Bls.Signatures.fastAggregateVerify
  cases h : BlsAggregateKeys.reference ks with
  | ok p => rw [h] at bad; exact False.elim (bad rfl)
  | error e => unfold BlsAggregateKeys.reference at h; rw [h]; rfl

theorem compress_point {m : Arm64.Memory} {address : BitVec 64} {ks : Keys} {p : G1 Fp}
    (ok : BlsAggregateKeys.reference ks = .ok p) (value : pointValue m address = coordinates p) :
    BlsG1Neg.Valid (readPoint m address) ∧
    ∀ msg sig, verdict ks msg sig =
      BlsCoreVerify.verdict (BlsG1Compress.reference (readPoint m address)) msg sig := by
  obtain ⟨v,h⟩ := BlsG1Mul.decoded_point value
  refine ⟨v,fun msg sig => ?_⟩
  unfold verdict reference EthLib.Cryptography.Bls.Signatures.fastAggregateVerify
  unfold BlsAggregateKeys.reference at ok
  rw [ok]
  change _ = BlsCoreVerify.verdict (G1.compress (decode (readPoint m address))) msg sig
  rw [h]
  rfl

#print axioms accepted
#print axioms rejected
#print axioms compress_point

end Crypto.BlsFastVerify
