import Reference.KzgChallenge

open Crypto.Kzg.Challenge
open EthLib.Cryptography.Kzg (Blob Bytes48)

private def zeroBlob : Blob := ⟨Array.replicate 131072 0, by simp [EthLib.Cryptography.Kzg.Constants.BYTES_PER_BLOB,
    EthLib.Cryptography.Kzg.Constants.BYTES_PER_FIELD_ELEMENT,
    EthLib.Cryptography.Kzg.Constants.FIELD_ELEMENTS_PER_BLOB]⟩

private def infinity : Bytes48 :=
  ⟨#[0xc0] ++ Array.replicate 47 0, by simp⟩

-- Hashlib SHA-256 of the zero blob and compressed infinity, then integer reduction
-- and conversion to the 32-byte little-endian Montgomery representation.
private def expected : Array UInt8 := #[0x7f, 0x28, 0xe2, 0x0c, 0xb2, 0x09, 0xd6, 0x24, 0xfa, 0xa0, 0x81, 0x2a, 0x71, 0xe2, 0x77, 0xf3, 0x61, 0xe3, 0xb6, 0x05, 0xdc, 0xef, 0xc1, 0xe2, 0x3c, 0xec, 0x2a, 0x24, 0x2e, 0x22, 0xe8, 0x60]

set_option maxRecDepth 10000 in
#eval show IO Unit from do
  unless (referenceBytes zeroBlob infinity).toArray == expected do
    throw (IO.userError "KZG challenge: zero blob/infinity vector differs")
