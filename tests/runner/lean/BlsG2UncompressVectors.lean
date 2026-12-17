import Reference.BlsG2Uncompress

open EthLib.Cryptography.Bls (G1 G2)
open Crypto.BlsG2Uncompress

private def runVectors : IO Unit := do
  let g := G2.generator
  for p in [G1.zero, g, G1.neg g] do
    let bytes := G2.compress p
    let some q := (G2.uncompress bytes).toOption
      | throw (IO.userError "EthLib rejected a compressed point")
    unless G2.compress q == bytes && status bytes == 0 do
      throw (IO.userError "G2 uncompression failed to round trip")
  for bytes in [Vector.replicate 96 0, G2.infinityBytes.set 0 0xe0,
      G2.infinityBytes.set 95 1, G2.infinityBytes.set 0 0x80, Vector.replicate 96 0xbf] do
    unless (reference bytes).isNone && status bytes == 10 do
      throw (IO.userError "G2 uncompression accepted an invalid encoding")
  IO.println "BLS G2 uncompression reference vectors passed"

#eval runVectors
