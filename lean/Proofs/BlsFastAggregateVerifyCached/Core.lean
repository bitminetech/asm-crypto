import Proofs.BlsCoreVerify.Agreement
import Proofs.BlsFastAggregateVerifyCached.Affine

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached

open EthLib.Cryptography.Bls (Fp G1 G2 pairingCheck pairFactor)
open EthLib.Cryptography.Bls.Signatures (DST)
open EthLib.Cryptography.Bls.HashToCurve (hashToG2)
open Crypto.BlsG2Uncompress (Input)
open Crypto.BlsG1InSubgroup (isInfinity_false)
open scoped EthLib.Cryptography.Bls.Fp

variable {p : G1 Fp}

theorem neg_factor (finite : p.z ≠ 0) (q : G2) :
    pairFactor ((normalized p).neg,q) = pairFactor (p.neg,q) := by
  have a : (normalized p).neg.isInfinity = false := isInfinity_false (p := (normalized p).neg) one_ne_zero
  have b : p.neg.isInfinity = false := isInfinity_false (p := p.neg) finite
  simp only [pairFactor,a,b,normalized_neg]

theorem normalized_pairing (finite : p.z ≠ 0) (r q : G2) :
    pairingCheck #[(G1.generator,r),((normalized p).neg,q)] =
    pairingCheck #[(G1.generator,r),(p.neg,q)] := by
  simp only [pairingCheck,List.filterMap_toArray,List.filterMap_cons,neg_factor finite]

theorem normalized_verification (finite : p.z ≠ 0) (msg : ByteArray) (sig : Input) :
    BlsCoreVerifyPoint.reference (normalized p) msg sig = BlsCoreVerifyPoint.reference p msg sig := by
  unfold BlsCoreVerifyPoint.reference
  cases G2.uncompress sig with
  | error => rfl
  | ok r =>
    cases (hashToG2 msg DST : Except _ G2) with
    | error => rfl
    | ok q => exact congrArg (fun x => EthLib.Cryptography.Bls.Signatures.signatureSubgroupCheck r && x) (normalized_pairing finite r q)

#print axioms neg_factor
#print axioms normalized_pairing
#print axioms normalized_verification

end Crypto.BlsFastAggregateVerifyCached
