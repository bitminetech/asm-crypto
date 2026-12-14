import Reference.BlsG1AddAffine

open Crypto.BlsG1AddAffine (reference)
open Crypto.BlsG1Double (coordinates)
open Crypto.BlsFp6Mul (fromFp)
open EthLib.Base.ByteOrder (toLE)
open EthLib.Cryptography.Bls (Fp G1)

private def emit (p : G1 Fp) (q : Fp × Fp) : IO Unit := do
  let (x, y, z) := coordinates p
  let a := fromFp q.1
  let b := fromFp q.2
  let (u, v, w) := reference ⟨toLE 48 x, toLE 48 y, toLE 48 z⟩ ⟨toLE 48 a, toLE 48 b⟩
  IO.println s!"{x} {y} {z} {a} {b} {u} {v} {w}"

/-- Exercise infinity, doubling, opposite points and the generic path with nontrivial Z. -/
def main : IO Unit := do
  let g : G1 Fp := G1.generator
  for i in [1:33] do
    let p := G1.mulNat g i
    let q := G1.toAffine p
    emit G1.zero q
    emit p q
    emit p (G1.toAffine (-p))
    emit p (G1.toAffine (G1.mulNat g (i + 17)))
