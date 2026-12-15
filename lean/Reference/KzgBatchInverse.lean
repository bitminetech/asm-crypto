import Reference.KzgFrInverse

namespace Crypto.Kzg.BatchInverse
open Crypto.Kzg.FrInverse (encodeValue decodeValue)
open EthLib.Cryptography.Bls (Fr)

/-- Inputs and outputs are the unsigned values of 32-byte, little-endian
    canonical Montgomery residues. Zero entries are valid inputs. -/
def reference (xs : List Nat) : List Nat :=
  (Fr.batchInverse (xs.map decodeValue).toArray).toList.map encodeValue

end Crypto.Kzg.BatchInverse
