import Proofs.BlsFp2AddCompatEqual
import Proofs.BlsFp2AddStandard.EthLibAdapter

open Crypto.Baseline
open Crypto.BlsFp2Add (Element)
open Crypto.BlsFpNeg (modulus)
open EthLib.Base.ByteOrder (ofLE)

namespace Crypto.BlsFp2AddCompat

open Crypto.BlsFp2Add

example (a b : Element)
    (ha0 : ofLE a.c0 < modulus)
    (ha1 : ofLE a.c1 < modulus)
    (hb0 : ofLE b.c0 < modulus)
    (hb1 : ofLE b.c1 < modulus) :
    BlsFp2AddStandard.ethlibReference a b = reference a b :=
  BlsFp2AddStandard.ethlib_agreement a b ha0 ha1 hb0 hb1

-- The cross-platform runner's direct call.
example :
    let a : BlsFp2Add.Coefficients := ⟨⟨7, 0, 0, 0, 0, 0⟩, ⟨3, 0, 0, 0, 0, 0⟩⟩
    let b : BlsFp2Add.Coefficients := ⟨⟨5, 0, 0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩
    reference a.bytes b.bytes = (12, 5) ∧
    BlsFp2AddStandard.ethlibReference a.bytes b.bytes = (12, 5) := by
  decide +kernel

namespace ARM64

example : Stateless.Equal specification.requirements := bls_fp2_add.equal

example {base} (c : Invocation base) : specification.stepBound c = 67 := rfl

example {base} (c : Invocation base) (out : Arm64.State) (r : Result c out) :
    (readCoefficients out.mem (c.cpu.readReg64 .x0)).values =
      reference (readCoefficients c.cpu.mem (c.cpu.readReg64 .x1)).bytes (readCoefficients c.cpu.mem (c.cpu.readReg64 .x2)).bytes :=
  r.fieldValue

end ARM64

namespace X86_64

example : Stateless.Equal specification.requirements := bls_fp2_add.equal

example {base} (c : Invocation base) : specification.stepBound c = 104 := rfl

example {base} (c : Invocation base) (out : X86.Cpu) (r : Result c out) :
    (readCoefficients out (c.cpu.regs.get .rdi)).values =
      reference (readCoefficients c.cpu (c.cpu.regs.get .rsi)).bytes (readCoefficients c.cpu (c.cpu.regs.get .rdx)).bytes :=
  r.fieldValue

end X86_64

namespace RISCV64

example : Stateless.Equal sailTransfer.specification.requirements := bls_fp2_add.equal

example {base} (c : Invocation base) : specification.stepBound c = 298 := rfl

example {base} (c : Invocation base) (out : Crypto.RISCV64.CPU) (r : Result c out) :
    (readCoefficients out.mem (c.cpu.reg 10#5)).values =
      reference (readCoefficients c.cpu.mem (c.cpu.reg 11#5)).bytes (readCoefficients c.cpu.mem (c.cpu.reg 12#5)).bytes :=
  r.fieldValue

end RISCV64

end Crypto.BlsFp2AddCompat
