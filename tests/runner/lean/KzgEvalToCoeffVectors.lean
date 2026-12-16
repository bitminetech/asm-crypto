import Reference.KzgEvalToCoeff

open Crypto.Kzg.EvalToCoeff
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.FrSub (modulus)
open EthLib.Base.ByteOrder (toLE)
open EthLib.Cryptography.Kzg (computeRootsOfUnity)

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected destination for packed vectors")
  let one := 2^256 % modulus
  let roots := ((computeRootsOfUnity 4096).map encodeValue).toList
  let mut data := ByteArray.empty
  for sample in [0:6] do
    let input := (List.range 4096).map fun i =>
      match sample with
      | 0 => 0
      | 1 => one
      | 2 => if i == 1 then one else 0
      | 3 => if i == 4095 then modulus - 1 else 0
      | 4 => (i*one) % modulus
      | _ => ((i+1)^41 + i*one + 1) % modulus
    let expected := reference input
    unless expected.length == 4096 do throw (IO.userError "invalid coefficient count")
    for x in input ++ roots ++ expected do
      data := data ++ ByteArray.mk (toLE 32 x).toArray
  IO.FS.writeBinFile path data
