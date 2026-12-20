import Reference.KzgVerifyBlobKzgProof

open Crypto.Kzg.VerifyBlobKzgProof (Input reference status required)
open EthLib.Cryptography.Bls (G1 G2 Fp)
open EthLib.Base.ByteOrder (toBE)
open Crypto.Kzg.FrSub (modulus)
open EthLib.Cryptography.Kzg (Blob)
open Crypto.BlsFpNeg (FieldElement)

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

private def verify (blob : Blob) (c proof : FieldElement)
    (capacity code : Nat) (expected : Bool := false) : IO Unit := do
  let setup : EthLib.Cryptography.Kzg.TrustedSetup :=
    ⟨Vector.replicate _ G1.generator, Vector.replicate _ G1.generator, Vector.replicate _ G2.generator⟩
  let v : Input := ⟨setup,blob,c,proof,capacity⟩
  if capacity < required then
    unless (status v).toNat == code do throw (IO.userError "unexpected short-buffer status")
  else
    let result := reference v
    let actual := (Crypto.Kzg.VerifyBlobKzgProof.code result).toNat
    unless actual == code do throw (IO.userError s!"expected KZG status {code}, got {actual}")
    if code == 0 then
      let .ok verdict := result | throw (IO.userError "unexpected KZG verification error")
      unless verdict == expected do throw (IO.userError "KZG verdict mismatch")

#eval do
  let g := G1.compress (G1.generator : G1 Fp)
  let inf := G1.infinityBytes
  let invalid := toBE 48 0
  let z ← sampleBlob 0
  let u ← sampleBlob 1
  let first ← sampleBlob 4
  let middle ← sampleBlob 5
  let last ← sampleBlob 6
  verify z inf inf required 0 true
  verify z g inf required 0 false
  verify u g inf (required+8) 0 true
  verify u inf inf required 0 false
  verify z invalid g required 13
  verify first invalid invalid required 13
  verify middle invalid g required 13
  verify last invalid inf required 13
  verify z inf invalid required 14
  verify u g invalid required 14
  verify first inf invalid required 10
  verify middle g invalid required 10
  verify last inf invalid required 10
  verify last g g required 10
  verify first invalid invalid 8 1
  verify z inf inf (required-8) 1
  IO.println "16 EthLib KZG blob verification vectors passed"
