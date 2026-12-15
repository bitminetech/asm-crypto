import Reference.KzgBatchInverse

open Crypto.Kzg.BatchInverse
open Crypto.Kzg.FrSub (modulus)
open EthLib.Base.ByteOrder (toLE)

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected destination for packed vectors")
  let one := 2^256 % modulus
  let edges := [0,1,modulus-1,one,modulus-one,2^64-1,2^128,2^192+1]
  let mut cases : List (List Nat) := [[],[0],[one],[1],[modulus-1],edges,edges.reverse,List.replicate 16 0,
    List.replicate 16 one,[0,one,0,0,one,0],List.replicate 16 (modulus-1)]
  for n in [1:17] do
    let mixed := (List.range n).map fun j =>
      if (j + n) % 3 = 0 then 0 else ((j+n+1) ^ 127 + n * one) % modulus
    cases := cases ++ [mixed]
  let mut data := ByteArray.empty
  for xs in cases do
    data := data ++ ByteArray.mk (toLE 8 xs.length).toArray
    let encoded : List (List Nat) := [xs, reference xs]
    for v in encoded do
      let padded : List Nat := v ++ List.replicate (16 - v.length) 0
      for x in padded do
        data := data ++ ByteArray.mk (toLE 32 x).toArray
  IO.FS.writeBinFile path data
