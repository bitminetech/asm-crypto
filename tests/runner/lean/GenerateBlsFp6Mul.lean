import Reference.BlsFp6MulEthLib

open EthLib.Base.ByteOrder (toLE)
open EthLib.Cryptography.Bls.Fp (modulus)
open Crypto.BlsFp6Mul (ethlibReference)

private def emit (a b c d e f g h i j k l : Nat) : IO Unit := do
  let ((r, s), (t, u), (v, w)) := ethlibReference
    ⟨⟨toLE 48 a, toLE 48 b⟩, ⟨toLE 48 c, toLE 48 d⟩, ⟨toLE 48 e, toLE 48 f⟩⟩
    ⟨⟨toLE 48 g, toLE 48 h⟩, ⟨toLE 48 i, toLE 48 j⟩, ⟨toLE 48 k, toLE 48 l⟩⟩
  IO.println s!"{a} {b} {c} {d} {e} {f} {g} {h} {i} {j} {k} {l} {r} {s} {t} {u} {v} {w}"

/-- Zero, basis products, equal operands and dense Montgomery representatives. -/
def main : IO Unit := do
  emit 0 0 0 0 0 0 0 0 0 0 0 0
  for k in [1, 2^384 % modulus, modulus / 2, modulus - 2, modulus - 1] do
    emit k 0 0 0 0 0 0 k 0 0 0 0
    emit 0 k 0 0 0 0 0 0 k 0 0 0
    emit 0 0 k 0 0 0 0 0 0 0 k 0
    emit 0 0 0 k 0 0 0 0 0 0 0 k
    emit 0 0 0 0 k 0 0 0 0 0 k 0
    emit 0 0 0 0 0 k 0 0 0 k 0 0
    emit k k k k k k k k k k k k
  let mut seed := 38106
  for _ in [:64] do
    let next := fun x : Nat => (x * x + 29) % modulus
    let a := next seed
    let b := next a
    let c := next b
    let d := next c
    let e := next d
    let f := next e
    let g := next f
    let h := next g
    let i := next h
    let j := next i
    let k := next j
    seed := next k
    emit a b c d e f g h i j k seed
