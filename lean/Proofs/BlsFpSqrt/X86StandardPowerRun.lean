import Proofs.BlsFpSqrt.X86StandardPowerChild
import Proofs.BlsFpPow.X86StandardFunctional

namespace Crypto.BlsFpSqrt.X86_64.Standard

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFp6Mul (toFp fromFp)
open EthLib.Base.ByteOrder (ofLE ofLE_toLE)
open EthLib.Cryptography.Bls (Fp)

theorem actual_power {fast : Bool} {base : Val} (c : Invocation fast base) :
    ∃ out events,
      Crypto.BlsFpPow.X86_64.Standard.Native fast (powerAt fast base) (powerAuthority c)
        (powerEntry c) events out ∧
      Crypto.BlsFpPow.X86_64.Standard.Result (checkedPowerInvocation c) out := by
  cases fast with
  | false => exact Crypto.BlsFpPow.X86_64.Standard.StandardCall.serial (checkedPowerInvocation c)
  | true => exact Crypto.BlsFpPow.X86_64.Standard.ADX.serial (checkedPowerInvocation c)

private theorem decode_bytes (w : Words) :
    ofLE (Crypto.BlsFpPow.X86_64.Standard.bytes w) = w.value := by
  rw [Crypto.BlsFpPow.X86_64.Standard.bytes, ofLE_toLE]
  exact Nat.mod_eq_of_lt w.value_lt

theorem child_exponent {fast : Bool} {base : Val} (c : Invocation fast base) :
    (checkedPowerInvocation c).exponentWords.value = Crypto.BlsFpSqrt.exponent := by
  change (readLimbs (powerEntry c).mem
    (Crypto.BlsFpPow.X86_64.Standard.exponentArea (powerEntry c)).base).value = _
  rw [power_exponent c, limbs_kept _ _ _ c.literal.extent (by change 48 ≤ 48; decide)]
  · exact c.exponentMatch
  · intro p hit
    exact constants_stable c p (.inl hit)

theorem power_result_value {fast : Bool} {base : Val} (c : Invocation fast base) (out : Cpu)
    (result : Crypto.BlsFpPow.X86_64.Standard.Result (checkedPowerInvocation c) out) :
    (readLimbs out.mem (candidateArea c.cpu).base).value =
      fromFp (Fp.powNat (toFp (inputValue c.cpu)) Crypto.BlsFpSqrt.exponent) := by
  have value := congrArg ofLE result.value
  change ofLE (Crypto.BlsFpPow.X86_64.Standard.bytes
      (readLimbs out.mem (Crypto.BlsFpPow.X86_64.Standard.outputArea (powerEntry c)).base)) = _ at value
  rw [decode_bytes] at value
  unfold Crypto.BlsFpPow.reference Crypto.BlsFpPow.exponentValue at value
  change (readLimbs out.mem (Crypto.BlsFpPow.X86_64.Standard.outputArea (powerEntry c)).base).value =
    ofLE (EthLib.Base.ByteOrder.toLE 48 (fromFp (Fp.powNat
      (toFp (ofLE (Crypto.BlsFpPow.X86_64.Standard.bytes
        (readLimbs (powerEntry c).mem (Crypto.BlsFpPow.X86_64.Standard.baseArea (powerEntry c)).base))))
      (ofLE (Crypto.BlsFpPow.X86_64.Standard.bytes (checkedPowerInvocation c).exponentWords))))) at value
  rw [decode_bytes, decode_bytes, power_input c, power_input_value c, child_exponent c,
    ofLE_toLE, Nat.mod_eq_of_lt] at value
  · rwa [power_output c] at value
  · exact (Crypto.BlsFpSqrt.fromFp_canonical _).trans (by decide : modulus < 2 ^ (8 * 48))

end Crypto.BlsFpSqrt.X86_64.Standard
