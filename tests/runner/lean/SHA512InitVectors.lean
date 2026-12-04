import Reference.SHA512

open Crypto.Reference (sha512InitialWord sha512Init)

private def expected : Vector (BitVec 64) 8 := #v[
  0x6a09e667f3bcc908#64, 0xbb67ae8584caa73b#64, 0x3c6ef372fe94f82b#64, 0xa54ff53a5f1d36f1#64,
  0x510e527fade682d1#64, 0x9b05688c2b3e6c1f#64, 0x1f83d9abfb41bd6b#64, 0x5be0cd19137e2179#64]

private def primes : Vector Nat 8 := #v[2, 3, 5, 7, 11, 13, 17, 19]
private def roots : Vector Nat 8 :=
  #v[0x16a09e667f3bcc908, 0x1bb67ae8584caa73b, 0x23c6ef372fe94f82b, 0x2a54ff53a5f1d36f1,
     0x3510e527fade682d1, 0x39b05688c2b3e6c1f, 0x41f83d9abfb41bd6b, 0x45be0cd19137e2179]

example (i : Fin 8) : sha512InitialWord i = expected.get i := by
  have floors : ∀ j : Fin 8,
      roots.get j * roots.get j ≤ primes.get j * 2 ^ 128 ∧
      primes.get j * 2 ^ 128 < (roots.get j + 1) * (roots.get j + 1) := by decide +kernel
  have data : ∀ j : Fin 8, BitVec.ofNat 64 (roots.get j) = expected.get j := by decide +kernel
  change BitVec.ofNat 64 (Nat.sqrt (primes.get i * 2 ^ 128)) = expected.get i
  rw [← Nat.eq_sqrt.mpr (floors i)]
  exact data i

example : sha512Init.2 = (0#64, 0#64) := rfl
