import Reference.BlsFp12MulLine

open EthLib.Base.ByteOrder (toLE)
open EthLib.Cryptography.Bls.Fp (modulus)
open Crypto.BlsFp12MulLine (reference)

private def emit (x : Array Nat) : IO Unit := do
  let (((a, b), (c, d), (e, f)), ((g, h), (i, j), (k, l))) := reference
    ⟨⟨⟨toLE 48 x[0]!, toLE 48 x[1]!⟩, ⟨toLE 48 x[2]!, toLE 48 x[3]!⟩,
      ⟨toLE 48 x[4]!, toLE 48 x[5]!⟩⟩,
     ⟨⟨toLE 48 x[6]!, toLE 48 x[7]!⟩, ⟨toLE 48 x[8]!, toLE 48 x[9]!⟩,
      ⟨toLE 48 x[10]!, toLE 48 x[11]!⟩⟩⟩
    ⟨⟨toLE 48 x[12]!, toLE 48 x[13]!⟩, ⟨toLE 48 x[14]!, toLE 48 x[15]!⟩,
      ⟨toLE 48 x[16]!, toLE 48 x[17]!⟩⟩
  IO.println (String.intercalate " " ((x.toList ++ [a,b,c,d,e,f,g,h,i,j,k,l]).map toString))

/-- Sparse and dense factors, including equal input prefixes and boundary residues. -/
def main : IO Unit := do
  let zero := Array.replicate 18 0
  emit zero
  for k in [1, 2^384 % modulus, modulus - 1] do
    for i in [:12] do
      emit ((zero.set! i k).set! (12 + i % 6) k)
    for j in [:6] do
      emit (((Array.replicate 12 k) ++ Array.replicate 6 0).set! (12 + j) k)
    emit (Array.replicate 18 k)
  let mut seed := 38113
  for _ in [:42] do
    let mut x := #[]
    for _ in [:18] do
      seed := (seed * seed + 29) % modulus
      x := x.push seed
    emit x
