import Reference.KzgTrustedSetupOfBytes

open Crypto.Kzg.TrustedSetupOfBytes
open EthLib.Cryptography.Bls (G1 G2 Fp)

private def series {n : Nat} (k : Nat) (f : Nat → Vector UInt8 n) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity (n*k)
  for i in [:k] do
    for byte in (f i).toArray do
      b := b.push byte
  return b

private def invalid (v : Input) : IO Unit := do
  unless status v == 21 do throw (IO.userError "accepted invalid trusted setup")

private def check (special : Bool) : IO Unit := do
  let x := G1.compress (G1.generator : G1 Fp)
  let y := G2.compress G2.generator
  let a := series 4096 fun i => if special && (i == 1 || i == 1536) then x else G1.infinityBytes
  let b := series 4096 fun i => if special && i == 4095 then x else G1.infinityBytes
  let c := series 65 fun i => if special && i == 64 then y else G2.infinityBytes
  let .ok out := reference ⟨a,b,c⟩ | throw (IO.userError "rejected valid trusted setup")
  for i in [:4096] do
    let expected := if special && (i == 6 || i == 2048) then x else G1.infinityBytes
    unless G1.compress out.g1LagrangeBrp[i]! == expected &&
        G1.compress out.g1Monomial[i]! == (if special && i == 4095 then x else G1.infinityBytes) do
      throw (IO.userError s!"incorrect G1 output at {i}")
  for i in [:65] do
    unless G2.compress out.g2Monomial[i]! == (if special && i == 64 then y else G2.infinityBytes) do
      throw (IO.userError s!"incorrect G2 output at {i}")
  unless special do
    for w in [a.extract 0 196607,a.push 0,a.set! 0 1,a.set! 196607 1] do
      invalid ⟨w,b,c⟩
      invalid ⟨a,w,c⟩
    for w in [c.extract 0 6239,c.push 0,c.set! 0 1,c.set! 6239 1] do
      invalid ⟨a,b,w⟩

#eval do
  check false
  check true
  IO.println "14 EthLib trusted setup vectors passed"
