import Proofs.BlsG1Mul.Scalar

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Mul
open Crypto.BlsG1Double (coordinates)
open Crypto.BlsFp6Mul (fromFp)
open EthLib.Cryptography (FieldOps)
open EthLib.Cryptography.Bls (Fp G1)

private theorem one_encoding : fromFp (FieldOps.one : Fp) = 2^384 % Crypto.BlsFpNeg.modulus := by decide +kernel
private theorem zero_encoding : fromFp (FieldOps.zero : Fp) = 0 := by decide +kernel

theorem infinity_coordinates : coordinates (G1.zero : G1 Fp) =
    (2^384 % Crypto.BlsFpNeg.modulus, 2^384 % Crypto.BlsFpNeg.modulus, 0) :=
  Prod.ext one_encoding (Prod.ext one_encoding zero_encoding)

#print axioms infinity_coordinates
end Crypto.BlsG1Mul
