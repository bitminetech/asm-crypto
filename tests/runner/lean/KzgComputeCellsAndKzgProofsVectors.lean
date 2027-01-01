import Reference.BlsFp6MulEthLib
import Reference.KzgComputeCellsAndKzgProofs
import Reference.KzgFrSub

open Crypto.Kzg.ComputeCellsAndKzgProofs
open Crypto.Kzg.FrSub (modulus)
open EthLib.Base.ByteOrder (toBE toLE)
open EthLib.Cryptography.Kzg (Blob TrustedSetup)
open EthLib.Cryptography.Bls (G1 G2 Fp)
open Crypto.BlsFp6Mul (fromFp)

private def setupPoint (i : Nat) : G1 :=
  let g := G1.generator
  match i % 5 with
  | 0 => g
  | 1 => g.neg
  | 2 => g.double
  | 3 => G1.zero
  | _ =>
    let z := Fp.ofNat (i+1)
    ⟨g.x * (z*z), g.y * (z*z*z), z⟩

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

private def encodeSample (setup : TrustedSetup) (sample : Nat) : IO ByteArray := do
  let blob ← sampleBlob sample
  let okResult := reference required setup blob
  let mut data := ByteArray.empty
  for capacity in [8, required - 1, required, required + 8] do
    let (status, cells) :=
      if capacity < required then reference capacity setup blob else okResult
    data := data ++ ByteArray.mk (toLE 8 capacity).toArray
    data := data.push (UInt8.ofNat status.toNat)
    data := data ++ ByteArray.mk blob.toArray
    if let some (result, proofs) := cells then
      unless result.size == 128 && proofs.size == 128 do throw (IO.userError "unexpected cell count")
      for cell in result do
        data := data ++ ByteArray.mk cell.toArray
      for proof in proofs do
        data := data ++ ByteArray.mk proof.bytes.toArray
  return data

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected destination for packed vectors")
  let mut data := ByteArray.empty
  let setup : TrustedSetup :=
    ⟨Vector.replicate _ G1.zero, Vector.ofFn (fun i => setupPoint i.val), Vector.replicate _ G2.generator⟩
  for p in setup.g1Monomial.toArray do
    for x in [p.x,p.y,p.z] do
      data := data ++ ByteArray.mk (toLE 48 (fromFp x)).toArray
  let tasks ← (List.range 7).mapM fun sample =>
    IO.asTask (prio := Task.Priority.dedicated) (encodeSample setup sample)
  for task in tasks do
    let chunk ← IO.ofExcept task.get
    data := data ++ chunk
  IO.FS.writeBinFile path data
