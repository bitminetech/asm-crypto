import Reference.KzgComputeCells
import Reference.KzgFrSub

open Crypto.Kzg.ComputeCells
open Crypto.Kzg.FrSub (modulus)
open EthLib.Base.ByteOrder (toBE toLE)
open EthLib.Cryptography.Kzg (Blob)

def sampleBlob (sample : Nat) : IO Blob := do
  let mut data := ByteArray.empty
  for i in [0:4096] do
    let x := match sample with
      | 0 => 0
      | 1 => 1
      | 2 => if i == 4095 then modulus - 1 else 0
      | 3 => ((i+2)^41 + i + 1) % modulus
      | 4 => if i == 0 then modulus else 0
      | 5 => if i == 2037 then modulus + 1 else 1
      | _ => if i == 4095 then 2^256 - 1 else 0
    data := data ++ ByteArray.mk (toBE 32 x).toArray
  if h : data.data.size = 131072 then return ⟨data.data,h⟩
  throw (IO.userError "unexpected blob length")

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected destination for packed vectors")
  let mut data := ByteArray.empty
  for sample in [0:7] do
    let blob ← sampleBlob sample
    for capacity in [8, required - 1, required, required + 8] do
      let (status, cells) := reference capacity blob
      data := data ++ ByteArray.mk (toLE 8 capacity).toArray
      data := data.push (UInt8.ofNat status.toNat)
      data := data ++ ByteArray.mk blob.toArray
      if let some result := cells then
        unless result.size == 128 do throw (IO.userError "unexpected cell count")
        for cell in result do
          data := data ++ ByteArray.mk cell.toArray
  IO.FS.writeBinFile path data
