import Reference.KzgVerifyImpl

open Crypto.Kzg.VerifyImpl
open EthLib.Cryptography.Bls (G1 G2 Fr Fp)

private def point {F : Type} [EthLib.Cryptography.FieldOps F] (a : G1 F) (k : Int) :=
  if k == 0 then G1.zero else if k < 0 then G1.neg a else a

private def scalar (n : Int) : Fr :=
  if n < 0 then -Fr.ofNat n.natAbs else Fr.ofNat n.natAbs

private def check (s c p z y : Int) (expected : Bool) : IO Unit := do
  let a : Input := ⟨point G2.generator s,point G1.generator c,point G1.generator p,scalar z,scalar y⟩
  unless reference a == expected do
    throw (IO.userError s!"KZG pairing mismatch at {s}, {c}, {p}, {z}, {y}")

#eval do
  check 0 0 0 0 0 true
  check 1 0 0 1 0 true
  check 1 1 1 0 0 true
  check 1 1 0 0 0 false
  check 1 1 1 1 1 true
  check (-1) (-1) 1 0 0 true
  check (-1) 1 (-1) 0 0 true
  check 1 (-1) 1 2 0 true
  check 1 0 1 2 1 true
  check 1 1 (-1) 2 0 true
  check (-1) 1 1 (-1) 1 true
  check (-1) (-1) (-1) (-2) 0 true
  check 0 1 1 (-1) 0 true
  check 1 0 0 (-1) (-1) false
  check 0 (-1) 0 2 (-1) true
  check 1 1 1 0 1 false
  check 1 1 1 (-1) (-1) true
  check 0 0 (-1) (-1) 1 true
  check 0 1 (-1) 2 (-1) true
  check 1 (-1) 0 1 1 false
  check (-1) 1 (-1) (-2) (-1) false
  check 1 1 (-1) 1 0 false
  check 1 1 1 2 1 false
  check 0 0 1 1 1 true
  IO.println "24 EthLib KZG verifier vectors passed"
