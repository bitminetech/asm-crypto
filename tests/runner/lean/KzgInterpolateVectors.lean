import Reference.KzgInterpolate

open Crypto.Kzg.Interpolate
open Crypto.Kzg.FrInverse (decodeValue encodeValue)
open Crypto.Kzg.FrSub (modulus)
open EthLib.Base.ByteOrder (toLE)
open EthLib.Cryptography.Kzg (computeRootsOfUnity)

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected destination for packed vectors")
  let one := 2^256 % modulus
  let roots := ((computeRootsOfUnity 64).map encodeValue).toList
  let mut data := ByteArray.empty
  for sample in [0:6] do
    let input := (List.range 64).map fun i =>
      match sample with
      | 0 => 0
      | 1 => one
      | 2 => if i == 1 then one else 0
      | 3 => if i == 63 then modulus - 1 else 0
      | 4 => (i*one) % modulus
      | _ => ((i+1)^41 + i*one + 1) % modulus
    for shift in [0, one, modulus - one, 1, modulus - 1, 7*one % modulus] do
      let .ok expected := reference input shift | throw (IO.userError "cell interpolation failed")
      unless expected.length == 64 do throw (IO.userError "invalid coefficient count")
      let inverse := encodeValue (decodeValue shift).inverse
      for x in input ++ [shift] ++ roots ++ [inverse] ++ expected do
        data := data ++ ByteArray.mk (toLE 32 x).toArray
  IO.FS.writeBinFile path data
