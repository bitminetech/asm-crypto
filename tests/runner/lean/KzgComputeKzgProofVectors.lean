import Reference.KzgComputeKzgProof
import Reference.KzgFrSub
import Reference.BlsG1Compress

open Crypto.Kzg.ComputeKzgProof
open Crypto.Kzg.FrSub (modulus)
open EthLib.Base.ByteOrder (toBE toLE)
open EthLib.Cryptography.Kzg (Blob TrustedSetup rootsOfUnityBrp)
open EthLib.Cryptography.Bls (G1 G2 Fp Fr)
open Crypto.BlsFp6Mul (fromFp)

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

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected destination for packed vectors")
  let mut data := ByteArray.empty
  let setup : TrustedSetup :=
    ⟨Vector.ofFn (fun i => setupPoint i.val), Vector.replicate _ G1.zero, Vector.replicate _ G2.generator⟩
  for p in setup.g1LagrangeBrp.toArray do
    for x in [p.x,p.y,p.z] do
      data := data ++ ByteArray.mk (toLE 48 (fromFp x)).toArray
  let roots := rootsOfUnityBrp 4096
  let points : Array (Nat × Nat) := #[(0,0), (1,1), (2,Fr.val roots[4095]!), (3,7),
    (3,Fr.val roots[2137]!), (2,modulus-1), (0,modulus), (1,modulus+1), (3,2^256-1),
    (4,7), (5,modulus), (6,0)]
  for (sample,x) in points do
    let blob ← sampleBlob sample
    let z := toBE 32 x
    for capacity in [8, required - 1, required, required + 8] do
      let (status, result) := reference capacity setup blob z
      data := data ++ ByteArray.mk (toLE 8 capacity).toArray
      data := data.push (UInt8.ofNat status.toNat)
      data := data ++ ByteArray.mk blob.toArray
      data := data ++ ByteArray.mk z.toArray
      if let some (proof,y) := result then
        data := data ++ ByteArray.mk proof.bytes.toArray
        data := data ++ ByteArray.mk y.toArray
  IO.FS.writeBinFile path data
