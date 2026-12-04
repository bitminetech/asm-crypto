import Reference.Ed25519Freeze

open Crypto.Ed25519.Freeze (reference reduce)
open EthLib.Base.ByteOrder (toLE)

private def vectors : List (Nat × Nat) :=
  let p := 2 ^ 255 - 19
  [(0, 0), (1, 1), (p - 1, p - 1), (p, 0), (p + 1, 1),
   (2 ^ 255, 19), (2 ^ 255 + 1, 20), (2 * p - 1, p - 1),
   (2 * p, 0), (2 * p + 1, 1), (2 ^ 256 - 1, 37)]

example : vectors.all (fun (input, result) =>
    reference (toLE 32 input) == result && reduce input == result) = true := by
  decide +kernel
