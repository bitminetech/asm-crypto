import Reference.BlsG2Decode

open EthLib.Cryptography.Bls (G1 G2)
open Crypto.BlsG2Decode

private def runVectors : IO Unit := do
  let g := G2.generator
  for p in [G1.zero, g, G1.neg g] do
    let bytes := G2.compress p
    let some q := decoded bytes
      | throw (IO.userError "EthLib rejected a compressed point")
    unless G2.compress q == bytes && status bytes == 0 do
      throw (IO.userError "G2 decoding failed to round trip")
  for bytes in [Vector.replicate 96 0, G2.infinityBytes.set 0 0xe0,
      G2.infinityBytes.set 95 1, G2.infinityBytes.set 0 0x80, Vector.replicate 96 0xbf] do
    unless (reference bytes).isNone && status bytes == 10 do
      throw (IO.userError "G2 decoding accepted an invalid encoding")
  -- The two signs at x = (2, 0) parse to curve points outside the subgroup.
  for flag in [0x80, 0xa0] do
    let bytes := ((Vector.replicate 96 (0 : UInt8)).set 0 flag).set 95 2
    unless (G2.uncompress bytes).isOk && (reference bytes).isNone && status bytes == 10 do
      throw (IO.userError "G2 subgroup rejection disagrees with EthLib")
  IO.println "BLS G2 decode reference vectors passed"

#eval runVectors
