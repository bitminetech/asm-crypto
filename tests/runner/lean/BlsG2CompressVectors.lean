import Reference.BlsG2Compress

open Crypto.BlsG2Neg (Point)
open Crypto.BlsG2Compress (reference)
open Crypto.BlsFp6Mul (fromFp)
open Crypto.BlsFp2Add (Element)
open EthLib.Base.ByteOrder (toLE toBE)
open EthLib.Cryptography.Bls (Fp Fp2 G2)

private def coordinate (p : Fp2 Fp) : Element :=
  ⟨toLE 48 (fromFp p.c0), toLE 48 (fromFp p.c1)⟩

private def nativePoint (p : G2 Fp) : Point :=
  ⟨coordinate p.x, coordinate p.y, coordinate p.z⟩

private def vectors : IO Unit := do
  let g : G2 Fp := G2.generator
  let high := toBE 48 0x93e02b6052719f607dacd3a088274f65596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e
  let low := toBE 48 0x024aa2b2f08f0a91260805272dc51051c6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8
  let expected := high.append low
  unless reference (nativePoint g) == expected do
    throw (IO.userError "G2 compressed generator vector failed")
  let z : Fp2 Fp := ⟨Fp.ofNat 2, Fp.ofNat 3⟩
  let square := z * z
  unless reference (nativePoint ⟨g.x * square, g.y * (square * z), z⟩) == expected do
    throw (IO.userError "G2 compressed rescaled generator vector failed")
  unless reference (nativePoint ⟨g.x, -g.y, g.z⟩) == expected.set 0 0xb3 do
    throw (IO.userError "G2 compressed negative generator vector failed")
  unless reference (nativePoint ⟨g.x, g.y, 0⟩) == (Vector.replicate 96 0).set 0 0xc0 do
    throw (IO.userError "G2 compressed infinity vector failed")
  IO.println "BLS G2 compression reference vectors passed"

#eval vectors
