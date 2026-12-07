import Reference.BlsG1Affine

open Crypto.BlsG1Neg (Point)
open Crypto.BlsG1Affine (reference)
open Crypto.BlsFp6Mul (fromFp)
open EthLib.Base.ByteOrder (toLE)
open EthLib.Cryptography.Bls (Fp G1)

private def encodePoint (point : G1 Fp) : Point :=
  ⟨toLE 48 (fromFp point.x), toLE 48 (fromFp point.y), toLE 48 (fromFp point.z)⟩

private def vectors : IO Unit := do
  let generator : G1 Fp := G1.generator
  let expected := (fromFp generator.x, fromFp generator.y)
  unless reference (encodePoint generator) == expected do
    throw (IO.userError "G1 affine generator vector failed")
  let z : Fp := Fp.ofNat 2
  let zSquared := z * z
  let rescaled : G1 Fp := ⟨generator.x * zSquared, generator.y * (zSquared * z), z⟩
  unless reference (encodePoint rescaled) == expected do
    throw (IO.userError "G1 affine rescaled generator vector failed")
  let infinity : G1 Fp := ⟨generator.x, generator.y, (0 : Fp)⟩
  unless reference (encodePoint infinity) == ((0, 0) : Nat × Nat) do
    throw (IO.userError "G1 affine infinity vector failed")
  IO.println "BLS G1 affine reference vectors passed"

#eval vectors
