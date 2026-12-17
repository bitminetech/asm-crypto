import Reference.KzgG1Lincomb
import Reference.KzgFrInverse
import Reference.BlsG1Compress

open Crypto.Kzg.G1Lincomb (Point reference required)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.BlsFp6Mul (fromFp)
open EthLib.Base.ByteOrder (toLE)
open EthLib.Cryptography.Bls (Fp G1 Fr)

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
  for scalars in ([#[], #[0], #[1], #[1,1], #[0,255], #[256], #[65537,0,255,256,0,2,1,3],
      #[0,0,0,0,0,0,0,0], #[2^254,Fr.modulus-1,7,1,255,65536,256,0]] : List (Array Nat)) do
    let n := scalars.size
    let input := (Array.range n).map sample
    let xs := scalars.map Fr.ofNat
    let (status, some expected) := reference (required n) input xs
      | throw (IO.userError "missing point")
    unless status == 0 do throw (IO.userError "unexpected failure")
    let short := reference (required n - 1) input xs
    unless short.1 == 1 && short.2.isNone do throw (IO.userError "missing capacity failure")
    data := data ++ ByteArray.mk (toLE 8 n).toArray
    for p in input do
      for x in [p.x,p.y,p.z] do
        data := data ++ ByteArray.mk (toLE 48 (fromFp x)).toArray
    for a in xs do
      data := data ++ ByteArray.mk (toLE 32 (encodeValue a)).toArray
    for x in [expected.x,expected.y,expected.z] do
      data := data ++ ByteArray.mk (toLE 48 (fromFp x)).toArray
  IO.FS.writeBinFile path data
