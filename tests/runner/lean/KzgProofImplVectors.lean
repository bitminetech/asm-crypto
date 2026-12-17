import Proofs.KzgProofImpl.Reduction
import Reference.BlsG1Compress

open Crypto.Kzg.ProofImpl (reference arrayValues)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Base.ByteOrder (toLE)
open EthLib.Cryptography.Kzg (TrustedSetup rootsOfUnityBrp g1LincombPoints compressG1)
open EthLib.Cryptography.Bls (G1 G2 Fp Fr)
open Crypto.BlsFp6Mul (fromFp)

private def sampleValue (sample i : Nat) : Fr :=
  Fr.ofNat (match sample with
    | 0 => 0
    | 1 => 1
    | 2 => if i == 0 then Fr.modulus - 1 else 0
    | 3 => if i == 4095 then 17 else 0
    | 4 => (i+2)^41 + i + 1
    | _ => (i+3)^27 + i^2)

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
  let points := #[Fr.zero, Fr.ofNat 7, roots[0]!, roots[4095]!, roots[2137]!, Fr.ofNat (Fr.modulus-2)]
  for sample in [0:points.size] do
    let z := points[sample]!
    let poly := (Array.range 4096).map (sampleValue sample)
    let .ok (proof, y) := reference setup poly z
      | throw (IO.userError "unexpected EthLib proof failure")
    let .ok p := g1LincombPoints setup.g1LagrangeBrp.toArray (arrayValues z y poly.toList roots)
      | throw (IO.userError "unexpected combination failure")
    unless compressG1 p == proof.bytes do throw (IO.userError "proof encoding mismatch")
    for a in poly do
      data := data ++ ByteArray.mk (toLE 32 (encodeValue a)).toArray
    for a in [z,y] do
      data := data ++ ByteArray.mk (toLE 32 (encodeValue a)).toArray
    for x in [p.x,p.y,p.z] do
      data := data ++ ByteArray.mk (toLE 48 (fromFp x)).toArray
  IO.FS.writeBinFile path data
