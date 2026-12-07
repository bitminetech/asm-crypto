import Reference.BlsG1Compress

open Crypto.BlsG1Neg (Point)
open Crypto.BlsG1Compress (reference)
open Crypto.BlsFp6Mul (fromFp)
open EthLib.Base.ByteOrder (toLE toBE)
open EthLib.Cryptography.Bls (Fp G1)

private def nativePoint (p : G1 Fp) : Point :=
  ⟨toLE 48 (fromFp p.x), toLE 48 (fromFp p.y), toLE 48 (fromFp p.z)⟩

private def vectors : IO Unit := do
  let g : G1 Fp := G1.generator
  let expected := toBE 48 0x97f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb
  unless reference (nativePoint g) == expected do
    throw (IO.userError "G1 compressed generator vector failed")
  let z := Fp.ofNat 2
  let square := z * z
  unless reference (nativePoint ⟨g.x * square, g.y * (square * z), z⟩) == expected do
    throw (IO.userError "G1 compressed rescaled generator vector failed")
  unless reference (nativePoint ⟨g.x, -g.y, g.z⟩) == expected.set 0 0xb7 do
    throw (IO.userError "G1 compressed negative generator vector failed")
  unless reference (nativePoint ⟨g.x, g.y, 0⟩) == (Vector.replicate 48 0).set 0 0xc0 do
    throw (IO.userError "G1 compressed infinity vector failed")
  IO.println "BLS G1 compression reference vectors passed"

#eval vectors
