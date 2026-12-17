import Reference.KzgG1Fft
import Reference.KzgFrInverse
import Reference.BlsG1Compress
import EthLib.Cryptography.Kzg.Polynomials

open Crypto.Kzg.G1Fft (Point reference)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.BlsFp6Mul (fromFp)
open EthLib.Base.ByteOrder (toLE)
open EthLib.Cryptography.Bls (Fp G1)
open EthLib.Cryptography.Kzg (computeRootsOfUnity)

private def sample (i : Nat) : Point :=
  let g : Point := G1.generator
  match i % 8 with
  | 0 => g
  | 1 => g.neg
  | 2 => G1.zero
  | 3 => ⟨g.x, g.y, 0⟩
  | 4 => ⟨0, 0, 0⟩
  | 5 => g.double
  | 6 => g
  | _ =>
    let z := Fp.ofNat (i+1)
    ⟨g.x * (z*z), g.y * (z*z*z), z⟩

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a vector output path")
  let mut data := ByteArray.empty
  for n in [2, 4, 8, 16, 128] do
    let roots := computeRootsOfUnity n
    let input := (Array.range n).map sample
    let expected := reference input roots
    unless roots.size == n && expected.size == n do throw (IO.userError "wrong transform size")
    data := data ++ ByteArray.mk (toLE 8 n).toArray
    for p in input do
      for x in [p.x, p.y, p.z] do
        data := data ++ ByteArray.mk (toLE 48 (fromFp x)).toArray
    for a in roots do
      data := data ++ ByteArray.mk (toLE 32 (encodeValue a)).toArray
    for p in expected do
      data := data ++ ByteArray.mk (G1.compress p).toArray
  IO.FS.writeBinFile path data
