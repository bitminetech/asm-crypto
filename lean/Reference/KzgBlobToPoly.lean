import EthLib.Cryptography.Kzg.Polynomials
import Reference.KzgFrFromBytes
import Reference.KzgFrInverse

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly

open Crypto.Kzg.FrSub (ScalarBytes)
open Crypto.Kzg.FrInverse (encode)
open EthLib.Cryptography.Kzg (KzgError bytesToBlsField bytesToBlsFields)
open EthLib.Cryptography.Kzg.Constants (BYTES_PER_FIELD_ELEMENT)
open EthLib.Cryptography.Bls (Fr)

/-- Wire-format decoding for any valid count of contiguous 32-byte encodings. -/
def reference {count : Nat} (input : Vector UInt8 (count * BYTES_PER_FIELD_ELEMENT)) :
    Except KzgError (Array ScalarBytes) :=
  (bytesToBlsFields input).map (·.map encode)

/-- The bytes written to a disposable output before either success or the first invalid element. -/
def writtenPrefix : List ScalarBytes → List ScalarBytes
  | [] => []
  | head :: tail =>
    match bytesToBlsField head with
    | .ok value => encode value :: writtenPrefix tail
    | .error _ => []

def status (input : List ScalarBytes) : BitVec 64 :=
  if (writtenPrefix input).length = input.length then 0 else 10

end Crypto.Kzg.BlobToPoly
