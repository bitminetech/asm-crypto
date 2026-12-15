import Models.BlsFinalExponentiationImage
import Proofs.BlsFinalExponentiation.Plan

namespace Crypto.BlsFinalExponentiation

def Op.arm64Delta : Op → Int
  | .inverse => arm64InverseDelta
  | .conjugate => arm64ConjugateDelta
  | .multiply _ => arm64MultiplyDelta
  | .frobenius => arm64FrobeniusDelta
  | .power _ => arm64PowerDelta

def Op.x86Delta (adx : Bool) : Op → Int
  | .inverse => if adx then x86ADXInverseDelta else x86InverseDelta
  | .conjugate => if adx then x86ADXConjugateDelta else x86ConjugateDelta
  | .multiply _ => if adx then x86ADXMultiplyDelta else x86MultiplyDelta
  | .frobenius => if adx then x86ADXFrobeniusDelta else x86FrobeniusDelta
  | .power _ => if adx then x86ADXPowerDelta else x86PowerDelta

def Op.riscvDelta : Op → Int
  | .inverse => riscvInverseDelta
  | .conjugate => riscvConjugateDelta
  | .multiply _ => riscvMultiplyDelta
  | .frobenius => riscvFrobeniusDelta
  | .power _ => riscvPowerDelta

theorem exponent_table :
    exponentWords = [BitVec.ofNat 64 Exponent.x.value, BitVec.ofNat 64 Exponent.successor.value,
      BitVec.ofNat 64 Exponent.third.value] := by decide +kernel

theorem exponent_word (e : Exponent) : (BitVec.ofNat 64 e.value).toNat = e.value := by
  cases e <;> decide +kernel

end Crypto.BlsFinalExponentiation
