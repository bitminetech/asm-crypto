import Reference.BlsClearCofactor

open EthLib.Cryptography.Bls (G1 G2)
open Crypto.BlsClearCofactor (reference)

private def check (p : G2) : Bool :=
  G1.projectiveEq (reference p) (EthLib.Cryptography.Bls.HashToCurve.clearCofactor p)

private def runVectors : IO Unit := do
  let g : G2 := G2.generator
  for p in [G1.zero, g, G1.neg g, G1.double g, G1.add g (G1.double g)] do
    unless check p do throw (IO.userError "G2 cofactor clearing reference mismatch")
  IO.println "BLS G2 cofactor clearing reference vectors passed"

#eval runVectors
