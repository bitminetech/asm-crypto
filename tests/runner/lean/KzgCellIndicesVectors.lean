import Reference.KzgCellIndices

open Crypto.Reference.KzgCellIndices
open EthLib.Base.ByteOrder (toLE)

def checkVector (words : List Nat) (expected : Status) (readsExpected : Nat) : IO Unit := do
  let input := words.map (toLE 8)
  unless check input == expected && reads input == readsExpected do
    throw (IO.userError s!"KZG cell-index vector failed for {words}")

def main : IO Unit := do
  checkVector [] .ok 0
  checkVector [0, 127, 42] .ok 3
  checkVector [128, 127] .cellIndex 1
  checkVector [0, 1, 128, 2 ^ 64 - 1] .cellIndex 3
  checkVector [2 ^ 63] .cellIndex 1
  IO.println "KZG cell-index reference vectors passed"
