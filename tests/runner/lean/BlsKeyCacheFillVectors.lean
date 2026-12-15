import Reference.BlsKeyCacheFill
import Reference.BlsSkToPk

open Crypto.BlsKeyCacheFill
open EthLib.Cryptography.Bls (Fr BLSPubkey G1)
open EthLib.Base.ByteOrder (toBE toLE)

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected destination for packed vectors")
  let pk := fun n => (Crypto.BlsSkToPk.reference (toBE 32 n)).getD G1.infinityBytes
  let zero : BLSPubkey := Vector.replicate 48 0
  let bad : BLSPubkey := Vector.replicate 48 255
  let keys := [pk 1, G1.infinityBytes, pk 2, zero, pk (Fr.modulus - 1), bad, pk 3]
  let mut records := ByteArray.empty
  for key in keys do
    let e := fill key ⟨0,zero,zero,zero⟩
    records := records ++ ByteArray.mk (toLE 8 e.status.toNat).toArray
    for field in [e.key,e.x,e.y] do
      records := records ++ ByteArray.mk field.toArray
  IO.FS.writeBinFile path records
  IO.println s!"{keys.length} EthLib key cache entries generated"
