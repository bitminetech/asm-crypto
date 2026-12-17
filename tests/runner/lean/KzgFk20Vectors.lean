import Reference.KzgFk20
import Reference.KzgFrInverse
import Reference.BlsFp6MulEthLib

open Crypto.Kzg.Fk20 (reference)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Base.ByteOrder (toLE)
open EthLib.Cryptography.Kzg (TrustedSetup)
open EthLib.Cryptography.Bls (G1 G2 Fp Fr)
open Crypto.BlsFp6Mul (fromFp)

private def sampleValue (sample i : Nat) : Fr :=
  Fr.ofNat (match sample with
    | 0 => 0
    | 1 => if i < 64 then 1 else 0
    | 2 => if i == 64 then Fr.modulus - 1 else 0
    | 3 => if i == 4095 then 17 else 0
    | 4 => if i % 64 < 2 then i+1 else 0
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
    ⟨Vector.replicate _ G1.zero, Vector.ofFn (fun i => setupPoint i.val), Vector.replicate _ G2.generator⟩
  for p in setup.g1Monomial.toArray do
    for x in [p.x,p.y,p.z] do
      data := data ++ ByteArray.mk (toLE 48 (fromFp x)).toArray
  for sample in [:6] do
    let x : Vector Fr 4096 := Vector.ofFn (fun i => sampleValue sample i.val)
    let .ok (cells,proofs) := reference setup x
      | throw (IO.userError "unexpected EthLib FK20 failure")
    unless cells.size == 128 && proofs.size == 128 do
      throw (IO.userError "unexpected EthLib FK20 dimensions")
    for a in x.toArray do
      data := data ++ ByteArray.mk (toLE 32 (encodeValue a)).toArray
    for cell in cells do data := data ++ ByteArray.mk cell.toArray
    for proof in proofs do data := data ++ ByteArray.mk proof.bytes.toArray
  IO.FS.writeBinFile path data
