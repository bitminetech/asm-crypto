import Reference.BlsSkToPk

open Crypto.BlsSkToPk
open EthLib.Cryptography.Bls (Fr)
open EthLib.Base.ByteOrder (toBE)

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected destination for packed vectors")
  let r := Fr.modulus
  let samples := [0, 1, 2, 3, 7, 255, 256, 2^32 - 1, 2^64, 2^127 + 13, 2^192 + 1,
    2^254, r / 2, r - 2, r - 1, r, r + 1, 2^255, 2^256 - 1]
  let mut bytes := ByteArray.empty
  for n in samples do
    let key := toBE 32 n
    let result := reference key
    unless result.isSome == decide (n ≠ 0 ∧ n < r) do
      throw (IO.userError "unexpected secret key validity")
    bytes := bytes ++ ByteArray.mk key.toArray
    bytes := bytes.push (if result.isSome then 0 else 4)
    bytes := bytes ++ ByteArray.mk (result.getD (Vector.replicate 48 0)).toArray
  IO.FS.writeBinFile path bytes
  IO.println s!"{samples.length} EthLib public key derivation vectors generated"
