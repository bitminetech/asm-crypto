import Reference.BlsAggregateKeys
import Reference.BlsSkToPk

open Crypto.BlsAggregateKeys
open Crypto.BlsG1Uncompress (encodePoint)
open EthLib.Cryptography.Bls (Fr BLSPubkey G1)
open EthLib.Cryptography.Bls.Signatures (ethAggregatePubkeys)
open EthLib.Base.ByteOrder (toBE toLE)

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected destination for packed vectors")
  let pk := fun n => (Crypto.BlsSkToPk.reference (toBE 32 n)).getD G1.infinityBytes
  let a := pk 1
  let b := pk 2
  let c := pk 3
  let neg := pk (Fr.modulus - 1)
  let zero : BLSPubkey := Vector.replicate 48 0
  let bad : BLSPubkey := Vector.replicate 48 255
  let cases : List Keys := [[], [a], [neg], [a,a], [a,b], [a,neg], [a,neg,b], [c,b,a],
    [a,b,c,a,b,c,neg,a], [G1.infinityBytes], [zero], [bad,a], [a,bad,b], [a,b,zero],
    [a,neg,G1.infinityBytes], [a,b,c,neg,bad]]
  let mut records := ByteArray.empty
  for keys in cases do
    let result := reference keys
    let encoded := ethAggregatePubkeys keys.toArray
    let status : UInt8 := match result with
      | .ok _ => 0
      | .error .emptyPubkeyList => 9
      | .error _ => 5
    let p := encodePoint (result.toOption.getD G1.zero)
    records := records.push keys.length.toUInt8
    for i in [:8] do
      records := records ++ ByteArray.mk (keys[i]?.getD zero).toArray
    records := records.push status
    for field in [p.x,p.y,p.z,encoded.toOption.getD zero] do
      records := records ++ ByteArray.mk field.toArray
  IO.FS.writeBinFile path records
  IO.println s!"{cases.length} EthLib aggregation cases generated"
