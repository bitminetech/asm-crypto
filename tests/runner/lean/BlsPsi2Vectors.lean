import Reference.BlsPsi2

open Crypto.BlsFp2Add (Element)
open Crypto.BlsG2Neg (Point)
open Crypto.BlsPsi2 (reference)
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
  let multiplier : Fp := Fp.inverse (EthLib.Cryptography.BaseField.powNat (Fp.ofNat 2) ((Fp.modulus - 1) / 3))
  let expected := (fromFp2 (⟨multiplier, 0⟩ * generator.x), fromFp2 (-generator.y), fromFp2 1)
  unless reference (encodePoint generator) == expected do
    throw (IO.userError "BLS G2 psi2 generator vector failed")
  let z : Fp2 := ⟨Fp.ofNat 2, Fp.ofNat 1⟩
  let zz := z * z
  let rescaled : G2 := ⟨generator.x * zz, generator.y * (zz * z), z⟩
  unless reference (encodePoint rescaled) == expected do
    throw (IO.userError "BLS G2 psi2 rescaled generator vector failed")
  let infinity : G2 := ⟨generator.x, generator.y, 0⟩
  unless reference (encodePoint infinity) == (fromFp2 generator.x,fromFp2 generator.y,(0,0)) do
    throw (IO.userError "BLS G2 psi2 infinity vector failed")
  IO.println "BLS G2 psi2 reference vectors passed"

#eval vectors
