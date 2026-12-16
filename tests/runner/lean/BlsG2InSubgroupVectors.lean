import Reference.BlsG2InSubgroup

open EthLib.Cryptography.Bls (G1 G2)
open Crypto.BlsG2InSubgroup (test)

private def check (p : G2) : Bool :=
  test p == G2.inSubgroup p

private def runVectors : IO Unit := do
  let g : G2 := G2.generator
  for p in [G1.zero, g, G1.neg g, G1.double g, G1.add g (G1.double g)] do
    unless check p do throw (IO.userError "G2 subgroup membership reference mismatch")
  IO.println "BLS G2 subgroup membership reference vectors passed"

#eval runVectors
