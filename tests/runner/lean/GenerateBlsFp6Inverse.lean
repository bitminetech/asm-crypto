import Reference.BlsFp6Inverse

open EthLib.Base.ByteOrder (toLE)
open EthLib.Cryptography.Bls.Fp (modulus)
open Crypto.BlsFp6Inverse (reference)

private def emit (a b c d e f : Nat) : IO Unit := do
  let ((r, s), (t, u), (v, w)) := reference
    ⟨⟨toLE 48 a, toLE 48 b⟩, ⟨toLE 48 c, toLE 48 d⟩, ⟨toLE 48 e, toLE 48 f⟩⟩
  IO.println s!"{a} {b} {c} {d} {e} {f} {r} {s} {t} {u} {v} {w}"

/-- Canonical Montgomery residues, including zero and each basis vector. -/
def main : IO Unit := do
  emit 0 0 0 0 0 0
  for k in [1, 2^384 % modulus, modulus / 2, modulus - 2, modulus - 1] do
    emit k 0 0 0 0 0
    emit 0 k 0 0 0 0
    emit 0 0 k 0 0 0
    emit 0 0 0 k 0 0
    emit 0 0 0 0 k 0
    emit 0 0 0 0 0 k
    emit k k k k k k
  let mut seed := 38106
  for _ in [:64] do
    let next := fun x : Nat => (x * x + 29) % modulus
    let a := next seed
    let b := next a
    let c := next b
    let d := next c
    let e := next d
    seed := next e
    emit a b c d e seed
