import Reference.BlsSkToPk
import Reference.BlsG1Compress
import Proofs.BlsG1Mul.Finite
import Proofs.BlsG1Mul.GroupBridge

namespace Crypto.BlsSkToPk

open EthLib.Base (packBytes)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)
open EthLib.Cryptography.Bls (G1 Fr Fp)
open EthLib.Cryptography.Bls.Signatures (SecretKey skToPk)

set_option maxHeartbeats 2000000
set_option maxRecDepth 17000

abbrev generator : G1 Fp := G1.generator

theorem generator_curve :
    generator.y ^ 2 = generator.x ^ 3 + 4 * generator.z ^ 6 := by
  decide +kernel

theorem generator_valid : G1.Valid generator :=
  BlsG1Mul.valid_of_finite_onCurve _ (by decide +kernel) generator_curve

theorem generated (k : Nat) (hk : k < 2^256) :
    G1.compress (BlsG1Mul.reference k generator) =
      G1.compress (G1.mulNat generator k) := by
  have left : G1.Valid (BlsG1Mul.reference k generator) :=
    G1.valid_add (BlsG1Mul.run_valid k 256 generator G1.zero generator_valid G1.valid_zero)
      G1.valid_zero
  have right := G1.valid_mulNat generator_valid k
  obtain ⟨inf,aff⟩ := G1.Law.toAffine_congr Fp.embedding 4 left right
    (BlsG1Mul.reference_toPoint k generator generator_valid hk)
  unfold G1.compress
  rw [inf,aff]

def encoded (scalar : Vector UInt8 32) : Vector UInt8 48 :=
  G1.compress (BlsG1Mul.reference (ofLE scalar) generator)

theorem reference_eq (key : Vector UInt8 32) :
    reference key = (BlsSecretKey.reference key).map encoded := by
  unfold reference BlsSecretKey.reference
  cases (SecretKey.fromBytes (packBytes key)).toOption with
  | none => rfl
  | some sk =>
    have bound : sk.val.val < 2^256 := lt_trans sk.val.val_lt (by decide +kernel)
    change some (skToPk sk) = some (encoded (toLE 32 sk.val.val))
    unfold encoded
    rw [ofLE_toLE,Nat.mod_eq_of_lt (show sk.val.val < 256^32 from bound),generated _ bound]
    rfl

theorem status_eq (key : Vector UInt8 32) : status key = BlsSecretKey.status key := by
  simp only [status,BlsSecretKey.status,reference_eq,Option.isSome_map]

end Crypto.BlsSkToPk
