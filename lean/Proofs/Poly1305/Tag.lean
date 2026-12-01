import Proofs.Poly1305.Key
import Proofs.Poly1305.Emit

namespace Crypto.Poly1305

open Crypto.ChaCha20 (readBytes)
open EthLib.Base.ByteOrder (toLE)

theorem encode_mod (n : Nat) : toLE 16 (n % radix ^ 2) = toLE 16 n := by
  apply Vector.ext
  intro i hi
  simp only [toLE, Vector.getElem_ofFn, Nat.shiftRight_eq_div_pow]
  apply UInt8.toNat_inj.mp
  change n % radix ^ 2 / 2 ^ (8 * i) % 256 = n / 2 ^ (8 * i) % 256
  have period : radix ^ 2 = 2 ^ (8 * i) * (256 * 2 ^ (128 - (8 * i + 8))) := by
    unfold radix
    rw [← pow_mul, show (256 : Nat) = 2 ^ 8 by decide, ← pow_add, ← pow_add]
    congr 1
    omega
  rw [period, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]

def stateAccumulator (m : Arm64.Memory) (p : Word) : Nat :=
  accValue (m.read64 p) (m.read64 (p + 8#64)) (m.read64 (p + 16#64))

def stateAddend (m : Arm64.Memory) (p : Word) : Nat :=
  packWords (m.read64 (p + 48#64)) (m.read64 (p + 56#64))

def tagWords (m : Arm64.Memory) (p : Word) : Word × Word :=
  emitLimbs (m.read64 p) (m.read64 (p + 8#64)) (m.read64 (p + 16#64))
    (m.read64 (p + 48#64)) (m.read64 (p + 56#64))

theorem tagWords_reference (m : Arm64.Memory) (p : Word) (bound : stateAccumulator m p < 2 * modulus) :
    packWords (tagWords m p).1 (tagWords m p).2 =
      (stateAccumulator m p % modulus + stateAddend m p) % radix ^ 2 :=
  emitLimbs_reference _ _ _ (m.read64 (p + 48#64)) (m.read64 (p + 56#64)) bound

theorem tag_reference (initial result : Arm64.Memory) (state tag : Word)
    (low : result.read64 tag = (tagWords initial state).1)
    (high : result.read64 (tag + 8#64) = (tagWords initial state).2)
    (bound : stateAccumulator initial state < 2 * modulus) :
    readBytes result tag 16 = toLE 16 (stateAccumulator initial state % modulus + stateAddend initial state) := by
  conv_lhs => rw [read128_encode result tag]
  rw [read128_words, low, high, tagWords_reference initial state bound, encode_mod]

end Crypto.Poly1305
