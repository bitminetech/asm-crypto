import Reference.KzgVerifyKzgProof

open Crypto.Kzg.VerifyKzgProof (Input reference status required)
open EthLib.Cryptography.Bls (G1 G2 Fp)
open EthLib.Base.ByteOrder (toBE)
open Crypto.Kzg.FrSub (ScalarBytes)
open Crypto.BlsFpNeg (FieldElement)

private def verify (c : FieldElement) (z y : ScalarBytes) (proof : FieldElement)
    (capacity code : Nat) (expected : Bool := false) : IO Unit := do
  let setup : EthLib.Cryptography.Kzg.TrustedSetup :=
    ⟨Vector.replicate _ G1.generator, Vector.replicate _ G1.generator, Vector.replicate _ G2.generator⟩
  let v : Input := ⟨setup,c,z,y,proof,capacity⟩
  unless (status v).toNat == code do
    throw (IO.userError s!"expected KZG status {code}, got {(status v).toNat}")
  if code == 0 then
    let .ok result := reference v | throw (IO.userError "unexpected KZG verification error")
    unless result == expected do throw (IO.userError "KZG verdict mismatch")

#eval do
  let g := G1.compress (G1.generator : G1 Fp)
  let inf := G1.infinityBytes
  let invalid := toBE 48 0
  let z := toBE 32 0
  let u := toBE 32 1
  let bad := toBE 32 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
  verify g z z g required 0 true
  verify g u z g required 0 false
  verify g u u inf required 0 true
  verify inf z z inf required 0 true
  verify inf z u inf (required+8) 0 false
  verify g bad z invalid required 10
  verify g z bad invalid required 10
  verify inf bad bad invalid required 10
  verify invalid bad bad invalid required 13
  verify invalid z z g required 13
  verify g z z invalid required 14
  verify inf z z invalid required 14
  verify inf (toBE 32 (2^256-1)) z inf required 10
  verify g z bad g required 10
  verify invalid bad bad invalid 8 1
  verify g z z g (required-8) 1
  IO.println "16 EthLib KZG proof verification vectors passed"
