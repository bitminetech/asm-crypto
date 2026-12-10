import Reference.BlsG1Uncompress

open Crypto.BlsG1Uncompress (encodePoint reference status)
open EthLib.Base.ByteOrder (toBE)
open EthLib.Cryptography.Bls (Fp G1)

private def generator := toBE 48 0x97f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb
private def infinity := (Vector.replicate 48 (0 : UInt8)).set 0 0xc0

private def coords (p : Crypto.BlsG1Neg.Point) :=
  (p.x, p.y, p.z)

private def vectors : IO Unit := do
  let g : G1 Fp := G1.generator
  unless (reference generator).map coords == some (coords (encodePoint g)) do
    throw (IO.userError "G1 positive generator decoding failed")
  unless (reference (generator.set 0 0xb7)).map coords == some (coords (encodePoint ⟨g.x, -g.y, g.z⟩)) do
    throw (IO.userError "G1 negative generator decoding failed")
  unless (reference infinity).map coords == some (coords (encodePoint (G1.zero : G1 Fp))) do
    throw (IO.userError "G1 infinity decoding failed")
  for invalid in [generator.set 0 0x17, infinity.set 0 0xe0, infinity.set 47 1,
      (toBE 48 Fp.modulus).set 0 0x9a] do
    unless status invalid == 10 do
      throw (IO.userError "G1 invalid encoding accepted")
  IO.println "BLS G1 uncompression reference vectors passed"

#eval vectors
