import Reference.P256PublicKeyEthLib
import Reference.P256PublicKey

open Crypto.P256.PublicKey
open EthLib.Base.ByteOrder (toBE)

def main : IO Unit := do
  let edges := [0, order, 1, order - 1, 2, 3, 2^255, 2^256 - 1]
  let keys := edges ++ (List.range 24).map (fun i => (2^(10*i + 1) + 17*i + 1) % order)
  for k in keys do
    let ref := ethlibDerive k
    unless (derive k).map (fun bytes => ByteArray.mk bytes.toArray) == ref do
      throw (IO.userError "P-256 public key disagrees with EthLib")
    let result := match ref with
      | none => (4 : UInt8) :: List.replicate 65 (0xa5 : UInt8)
      | some bytes => (0 : UInt8) :: bytes.data.toList
    let row := (toBE 32 k).toList ++ result
    IO.println (String.intercalate " " (row.map (fun b => toString b.toNat)))
