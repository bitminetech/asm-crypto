import Reference.BlsFp12Mul

open EthLib.Base.ByteOrder (toLE)
open EthLib.Cryptography.Bls.Fp (modulus)
open Crypto.BlsFp12Mul (reference)

private def emit (a b c d e f g h i j k l m n o p q r s t u v w x : Nat) : IO Unit := do
  let (((r0, r1), ((r2, r3), (r4, r5))), ((r6, r7), ((r8, r9), (r10, r11)))) := reference
    ⟨⟨⟨toLE 48 a, toLE 48 b⟩, ⟨toLE 48 c, toLE 48 d⟩, ⟨toLE 48 e, toLE 48 f⟩⟩, ⟨⟨toLE 48 g, toLE 48 h⟩, ⟨toLE 48 i, toLE 48 j⟩, ⟨toLE 48 k, toLE 48 l⟩⟩⟩
    ⟨⟨⟨toLE 48 m, toLE 48 n⟩, ⟨toLE 48 o, toLE 48 p⟩, ⟨toLE 48 q, toLE 48 r⟩⟩, ⟨⟨toLE 48 s, toLE 48 t⟩, ⟨toLE 48 u, toLE 48 v⟩, ⟨toLE 48 w, toLE 48 x⟩⟩⟩
  IO.println s!"{a} {b} {c} {d} {e} {f} {g} {h} {i} {j} {k} {l} {m} {n} {o} {p} {q} {r} {s} {t} {u} {v} {w} {x} {r0} {r1} {r2} {r3} {r4} {r5} {r6} {r7} {r8} {r9} {r10} {r11}"

/-- Basis products, equal input pointers and dense Montgomery representatives. -/
def main : IO Unit := do
  emit 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
  for k in [1, 2^384 % modulus, modulus / 2, modulus - 2, modulus - 1] do
    emit k 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 k
    emit 0 k 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 k 0
    emit 0 0 k 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 k 0 0
    emit 0 0 0 k 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 k 0 0 0
    emit 0 0 0 0 k 0 0 0 0 0 0 0 0 0 0 0 0 0 0 k 0 0 0 0
    emit 0 0 0 0 0 k 0 0 0 0 0 0 0 0 0 0 0 0 k 0 0 0 0 0
    emit k k k k k k k k k k k k k k k k k k k k k k k k
  let mut seed := 38112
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
    let l := next k
    let m := next l
    let n := next m
    let o := next n
    let p := next o
    let q := next p
    let r := next q
    let s := next r
    let t := next s
    let u := next t
    let v := next u
    let w := next v
    seed := next w
    emit a b c d e f g h i j k l m n o p q r s t u v w seed
