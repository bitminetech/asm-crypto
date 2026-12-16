import Reference.KzgComputeChallenge
import Reference.KzgFrSub

open Crypto.Kzg.ComputeChallenge
open Crypto.Kzg.FrSub (modulus)
open EthLib.Base.ByteOrder (toBE toLE)
open EthLib.Cryptography.Kzg (Blob Bytes48)
open EthLib.Cryptography.Kzg.Constants (G1_POINT_AT_INFINITY)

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
    let generator : Bytes48 := toBE 48
      0x97f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb
    for b in [G1_POINT_AT_INFINITY, generator, toBE 48 0, toBE 48 (192 * 2^376 + 1)] do
      for capacity in [8, required - 1, required, required + 8] do
        let (status, output) := reference capacity blob b
        data := data ++ ByteArray.mk (toLE 8 capacity).toArray
        data := data.push (UInt8.ofNat status.toNat)
        data := data ++ ByteArray.mk blob.toArray ++ ByteArray.mk b.toArray
        if let some result := output then
          data := data ++ ByteArray.mk result.toArray
  IO.FS.writeBinFile path data
