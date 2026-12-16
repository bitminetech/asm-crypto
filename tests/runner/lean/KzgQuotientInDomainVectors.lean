import Reference.KzgQuotientInDomain

open Crypto.Kzg.QuotientInDomain
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.FrSub (modulus)
open EthLib.Base.ByteOrder (toLE)
open EthLib.Cryptography.Kzg (rootsOfUnityBrp)

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected destination for packed vectors")
  let roots := (rootsOfUnityBrp 4096).map encodeValue
  let one := 2^256 % modulus
  let mixed := (List.range 4096).map fun i => ((i+1)^41 + i*one + 1) % modulus
  let cases : List (Nat × Nat × List Nat) := [
    (roots[0]!, 0, List.replicate 4096 0),
    (roots[1]!, one, List.replicate 4096 one),
    (roots[0]!, mixed[0]!, mixed),
    (roots[2048]!, mixed[2048]!, mixed),
    (roots[4095]!, mixed[4095]!, mixed),
    (roots[127]!, 0, (List.range 4096).map fun i => if i = 127 then modulus-1 else 0),
    (0, modulus-1, mixed),
    (modulus-1, 1, mixed.reverse),
    (roots[255]!, modulus-1, roots.toList)]
  let mut data := ByteArray.empty
  for (z,y,poly) in cases do
    let expected := reference z poly y
    for x in z :: y :: expected :: poly do
      data := data ++ ByteArray.mk (toLE 32 x).toArray
  IO.FS.writeBinFile path data
