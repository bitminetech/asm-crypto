import Proofs.BlsPsi.X86ADXInvocation

namespace Crypto.BlsPsi.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView Event)
open Crypto.BlsPsi2 (readCoordinate)

theorem mul_value {base : Val} {a : Mul.Invocation base} {out : Cpu}
    (result : Mul.NativeResult a.toResources out) :
    readCoordinate (byteView out.mem) (a.cpu.regs.get .rdx) =
      BlsFp6Mul.product
        (readCoordinate (byteView a.cpu.mem) (a.cpu.regs.get .rdi))
        (readCoordinate (byteView a.cpu.mem) (a.cpu.regs.get .rsi)) := by
  have repr (f : BlsFp2Add.Coefficients) : BlsFp6MulV.representative f.bytes = f.values := by
    unfold BlsFp6MulV.representative BlsFp2Add.Coefficients.bytes BlsFp2Add.Coefficients.values
    rw [BlsFpNeg.ofLE_words,BlsFpNeg.ofLE_words]
  have value := result.value
  change (BlsFp2Mul.coeffs (byteView out.mem) (a.cpu.regs.get .rdx)).values =
    BlsFp2MulStandard.ethlibReference
      (BlsFp2Mul.coeffs (byteView a.cpu.mem) (a.cpu.regs.get .rdi)).bytes
      (BlsFp2Mul.coeffs (byteView a.cpu.mem) (a.cpu.regs.get .rsi)).bytes at value
  rw [BlsFp2MulStandard.ethlib_agreement _ _
    (by simpa only [BlsFp2Add.Coefficients.bytes, BlsFpNeg.ofLE_words] using a.leftCanonical.1)
    (by simpa only [BlsFp2Add.Coefficients.bytes, BlsFpNeg.ofLE_words] using a.leftCanonical.2)
    (by simpa only [BlsFp2Add.Coefficients.bytes, BlsFpNeg.ofLE_words] using a.rightCanonical.1)
    (by simpa only [BlsFp2Add.Coefficients.bytes, BlsFpNeg.ofLE_words] using a.rightCanonical.2),
    ← BlsFp6Mul.product_reference,repr,repr] at value
  exact value

end Crypto.BlsPsi.X86_64.ADX
