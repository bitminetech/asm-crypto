import Reference.BlsG2Affine

open Crypto.BlsFp2Add (Element)
open Crypto.BlsG2Neg (Point)
open Crypto.BlsG2Affine (reference)
open Crypto.BlsFp6Mul (fromFp2)
open EthLib.Base.ByteOrder (toLE)
open EthLib.Cryptography.Bls (Fp Fp2 G2)

private def encodeCoordinate (coordinate : Fp2) : Element :=
  let (c0, c1) := fromFp2 coordinate
  ⟨toLE 48 c0, toLE 48 c1⟩

private def encodePoint (point : G2) : Point :=
  ⟨encodeCoordinate point.x, encodeCoordinate point.y, encodeCoordinate point.z⟩

private def vectors : IO Unit := do
  let generator : G2 := G2.generator
  let expected := (fromFp2 generator.x, fromFp2 generator.y)
  unless reference (encodePoint generator) == expected do
    throw (IO.userError "G2 affine generator vector failed")
  let z : Fp2 := ⟨Fp.ofNat 2, Fp.ofNat 1⟩
  let zSquared := z * z
  let rescaled : G2 := ⟨generator.x * zSquared, generator.y * (zSquared * z), z⟩
  unless reference (encodePoint rescaled) == expected do
    throw (IO.userError "G2 affine rescaled generator vector failed")
  let infinity : G2 := ⟨generator.x, generator.y, (0 : Fp2)⟩
  unless reference (encodePoint infinity) == ((0, 0), (0, 0)) do
    throw (IO.userError "G2 affine infinity vector failed")
  IO.println "BLS G2 affine reference vectors passed"

#eval vectors
