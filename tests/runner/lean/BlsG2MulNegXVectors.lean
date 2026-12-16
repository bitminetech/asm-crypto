import Reference.BlsG2MulNegX

open EthLib.Cryptography.Bls (G1 G2 blsX)
open Crypto.BlsG2MulNegX (positive negative)

private def check (p : G2) : Bool :=
  G1.projectiveEq (positive p) (G1.mulNat p blsX) &&
  G1.projectiveEq (negative p) (EthLib.Cryptography.Bls.HashToCurve.mulNegX p)

private def runVectors : IO Unit := do
  let g : G2 := G2.generator
  for p in [G1.zero, g, G1.neg g, G1.double g, G1.add g (G1.double g)] do
    unless check p do throw (IO.userError "G2 signed-parameter multiplication reference mismatch")
  IO.println "BLS G2 signed-parameter multiplication reference vectors passed"

#eval runVectors
