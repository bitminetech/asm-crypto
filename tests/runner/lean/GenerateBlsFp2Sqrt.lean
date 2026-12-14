import Reference.BlsFp2Sqrt

open EthLib.Base.ByteOrder (toLE)
open EthLib.Cryptography.Bls.Fp (modulus)
open Crypto.BlsFp2Sqrt (reference)

private def emit (a b : Nat) : IO Unit := do
  let x := a * 2^384 % modulus
  let y := b * 2^384 % modulus
  match reference ⟨toLE 48 x, toLE 48 y⟩ with
  | some (u, v) => IO.println s!"{x} {y} 0 {u} {v}"
  | none => IO.println s!"{x} {y} 10 0 0"

/-- Exercise boundary residues, both pure-real root orientations and mixed inputs. -/
def main : IO Unit := do
  let edge := [0, 1, 2, modulus / 2, modulus - 2, modulus - 1]
  for x in edge do
    for y in edge do
      emit x y
  let mut seed := 38104
  for _ in [:64] do
    let x := (seed * seed + 17) % modulus
    seed := (x * x + 29) % modulus
    emit x seed
