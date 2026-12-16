import Reference.KzgCosetFft
import EthLib.Cryptography.Kzg.Polynomials

open Crypto.Kzg.CosetFft
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.FrSub (modulus)
open EthLib.Base.ByteOrder (toLE)
open EthLib.Cryptography.Kzg (computeRootsOfUnity)

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected destination for packed vectors")
  let one := 2^256 % modulus
  let mut data := ByteArray.empty
  for n in [2, 4, 8, 16, 32, 64, 128, 4096, 8192] do
    let roots := ((computeRootsOfUnity n).map encodeValue).toList
    let input := (List.range n).map fun i =>
      if i == 0 then modulus-1 else if i == 1 then 0 else ((i+1)^41 + i*one + 1) % modulus
    for inverse in [false,true] do
      let expected := reference input roots inverse
      unless expected.length == n do throw (IO.userError "invalid transform length")
      data := data ++ ByteArray.mk (toLE 8 n).toArray
      data := data ++ ByteArray.mk (toLE 8 (if inverse then 1 else 0)).toArray
      for x in input ++ roots ++ expected do
        data := data ++ ByteArray.mk (toLE 32 x).toArray
  IO.FS.writeBinFile path data
