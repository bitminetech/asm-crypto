import Proofs.BlsFpPow.ARMStandardProductMemory
import Proofs.BlsFpPow.Storage

namespace Crypto.BlsFpPow.ARM64.Standard

open Arm64
open Crypto.Poly1305 (Word)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpMul (referenceValue)
open Crypto.BlsFp6Mul (fromFp)
open EthLib.Cryptography (Montgomery)
open EthLib.Cryptography.Bls (Fp)

def powerValue (base : Fp) (exponent : Nat) : Nat := fromFp (Fp.powNat base exponent)

theorem power_product (base : Fp) (a b : Nat) :
    referenceValue (powerValue base a) (powerValue base b) = powerValue base (a + b) := by
  unfold powerValue
  rw [← Crypto.BlsFpPow.encoded_product]
  congr 1
  apply Montgomery.toZMod_injective
  change Montgomery.toZMod ((base ^ a) * (base ^ b)) = Montgomery.toZMod (base ^ (a + b))
  rw [Montgomery.toZMod_mul, Montgomery.toZMod_pow, Montgomery.toZMod_pow, Montgomery.toZMod_pow, pow_add]

theorem SlotProduct.power {base : Word} {c : Invocation base} {s out : State}
    {dst left right : Slot} {result : Words} (product : SlotProduct c s out dst left right result)
    (a : Fp) (m n : Nat)
    (first : (readWords s.mem (slot c.cpu left).base).value = powerValue a m)
    (second : (readWords s.mem (slot c.cpu right).base).value = powerValue a n) :
    (readWords out.mem (slot c.cpu dst).base).value = powerValue a (m + n) := by
  rw [product.value, first, second, power_product]

end Crypto.BlsFpPow.ARM64.Standard
