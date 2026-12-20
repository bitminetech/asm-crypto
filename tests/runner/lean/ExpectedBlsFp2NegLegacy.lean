import Proofs.BlsFp2NegLegacyEqual

open Crypto.Baseline
open Crypto.BlsFp2Add (Element)
open Crypto.BlsFpNeg (modulus)
open EthLib.Base.ByteOrder (ofLE)

namespace Crypto.BlsFp2NegLegacy

example (a : Element) (low : ofLE a.c0 < modulus) (high : ofLE a.c1 < modulus) :
    BlsFp2Neg.reference a = BlsFp2NegStandard.ethlibReference a :=
  ethlib_agreement a low high

example :
    let a : BlsFp2Add.Coefficients := ⟨⟨7, 0, 0, 0, 0, 0⟩, ⟨3, 0, 0, 0, 0, 0⟩⟩
    BlsFp2Neg.reference a.bytes = (modulus - 7, modulus - 3) ∧
    BlsFp2NegStandard.ethlibReference a.bytes = (modulus - 7, modulus - 3) := by
  decide +kernel

namespace ARM64
open Crypto.BlsFp2Neg.ARM64 (specification Invocation Result readCoefficients)

example : Stateless.Equal specification.requirements := bls_fp2_neg_legacy.equal
example {base} (c : Invocation base) : specification.stepBound c = 59 := rfl
example {base} (c : Invocation base) (out : Arm64.State) (r : Result c out) :
    (readCoefficients out.mem (c.cpu.readReg64 .x0)).values =
      BlsFp2Neg.reference (readCoefficients c.cpu.mem (c.cpu.readReg64 .x1)).bytes :=
  r.fieldValue

end ARM64

open Crypto.BlsFp2Add.ARM64 (readCoefficients)

namespace X86_64

example : Stateless.Equal (specification false).requirements := bls_fp2_neg_legacy.baseline
example : Stateless.Equal (specification true).requirements := bls_fp2_neg_legacy.accelerated
example {adx base} (c : Invocation adx base) : (specification adx).stepBound c = 149 := rfl
example {adx base} (c : Invocation adx base) (out : X86.Cpu) (r : Result c out) :
    (readCoefficients (Crypto.X86_64.byteView out.mem) (c.cpu.regs.get .rdi)).values =
      BlsFp2Neg.reference (readCoefficients (Crypto.X86_64.byteView c.cpu.mem) (c.cpu.regs.get .rsi)).bytes :=
  r.value

end X86_64

namespace RISCV64

example : Stateless.Equal sailTransfer.specification.requirements := bls_fp2_neg_legacy.equal
example {base} (c : Invocation base) : specification.stepBound c = 253 := rfl
example {base} (c : Invocation base) (out : Crypto.RISCV64.CPU) (r : Result c out) :
    (readCoefficients out.mem (c.cpu.reg 10#5)).values =
      BlsFp2Neg.reference (readCoefficients c.cpu.mem (c.cpu.reg 11#5)).bytes :=
  r.value

end RISCV64
end Crypto.BlsFp2NegLegacy
