import Models.BlsSkToPkImage
import Proofs.BlsSkToPk.Scalar

namespace Crypto.BlsSkToPk

open Crypto.BlsG1Double (pointValue coordinates readPoint decode)
open Crypto.BlsSecretKey (KeyBytes keyValue)
open EthLib.Cryptography.Bls (G1)
set_option maxHeartbeats 1800000

theorem literal_coordinates :
    Image.generatorX = BlsFp6Mul.fromFp generator.x ∧
    Image.generatorY = BlsFp6Mul.fromFp generator.y ∧
    Image.fieldOne = BlsFp6Mul.fromFp generator.z := by
  decide +kernel

def product (key : KeyBytes) := BlsG1Mul.reference (keyValue key) generator

theorem compress_product {m : Arm64.Memory} {p : BitVec 64} {key : KeyBytes}
    (value : pointValue m p = coordinates (product key)) (ok : accepted key = true) :
    BlsG1Neg.Valid (readPoint m p) ∧
    reference key = some (BlsG1Compress.reference (readPoint m p)) := by
  obtain ⟨v,h⟩ := BlsG1Mul.decoded_point value
  refine ⟨v,?_⟩
  change reference key = some (G1.compress (decode (readPoint m p)))
  rw [h]
  exact accepted_result ok

end Crypto.BlsSkToPk
