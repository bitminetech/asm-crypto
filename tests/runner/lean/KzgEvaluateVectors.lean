import Reference.KzgEvaluate

open Crypto.Kzg.Evaluate
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.FrSub (modulus)
open EthLib.Base.ByteOrder (toLE)
open EthLib.Cryptography.Kzg (rootsOfUnityBrp)

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected destination for packed vectors")
  let roots := (rootsOfUnityBrp 4096).map encodeValue
  let one := 2^256 % modulus
  let mixed := (List.range 4096).map fun i => ((i+1)^41 + i*one + 1) % modulus
  let cases : List (Nat × List Nat) := [
    (roots[0]!, List.replicate 4096 0),
    (roots[1]!, List.replicate 4096 one),
    (roots[0]!, mixed),
    (roots[2048]!, mixed),
    (roots[4095]!, mixed),
    (roots[127]!, (List.range 4096).map fun i => if i = 127 then modulus-1 else 0),
    (0, mixed),
    (modulus-1, mixed.reverse),
    (137*one % modulus, roots.toList)]
  let mut data := ByteArray.empty
  for (z,poly) in cases do
    let .ok expected := reference z poly | throw (IO.userError "invalid evaluation width")
    for x in z :: expected :: poly do
      data := data ++ ByteArray.mk (toLE 32 x).toArray
  IO.FS.writeBinFile path data
