import Reference.BlsEthAggregatePubkeys
import Proofs.BlsAggregateKeys.Agreement
import Proofs.BlsG1Mul.Representation

namespace Crypto.BlsEthAggregatePubkeys

open Crypto.BlsAggregateKeys (Keys eth_agrees)
open Crypto.BlsG1Double (pointValue coordinates readPoint decode)
open EthLib.Cryptography.Bls (G1 Fp)

set_option maxHeartbeats 1500000

theorem status_eq (ks : Keys) : status ks = BlsAggregateKeys.status ks := by
  unfold status reference BlsAggregateKeys.status
  rw [eth_agrees]
  cases BlsAggregateKeys.reference ks with
  | ok p => rfl
  | error e => cases e <;> rfl

theorem accepted (ks : Keys) (ok : status ks = 0#64) :
    ∃ p, BlsAggregateKeys.reference ks = .ok p := by
  rw [status_eq,BlsAggregateKeys.status] at ok
  cases h : BlsAggregateKeys.reference ks with
  | ok p => exact ⟨p,rfl⟩
  | error e => rw [h] at ok;cases e <;> simp at ok

theorem compress_point {m : Arm64.Memory} {address : BitVec 64} {keys : Keys} {p : G1 Fp}
    (ok : BlsAggregateKeys.reference keys = .ok p) (value : pointValue m address = coordinates p) :
    BlsG1Neg.Valid (readPoint m address) ∧
    reference keys = .ok (BlsG1Compress.reference (readPoint m address)) := by
  obtain ⟨v,h⟩ := BlsG1Mul.decoded_point value
  refine ⟨v,?_⟩
  change reference keys = .ok (G1.compress (decode (readPoint m address)))
  rw [h,reference,eth_agrees,ok]

end Crypto.BlsEthAggregatePubkeys
