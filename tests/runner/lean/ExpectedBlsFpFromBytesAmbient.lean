import Proofs.BlsFpFromBytesEqual

open Crypto.BlsFpFromBytes
open Crypto.BlsFpNeg (FieldElement modulus)
open EthLib.Base.ByteOrder (toLE)
open EthLib.Cryptography.Bls (Fp BlsError)

example (input : FieldElement) :
    Fp.fromBytesBE (inputBytes input) =
      if inputValue input < modulus then .ok (Fp.ofNat (inputValue input))
      else .error BlsError.nonCanonicalFieldElement :=
  parsed input

namespace Crypto.BlsFpFromBytes.StandardARM64

example : Crypto.Baseline.Stateless.Equal bls_fp_from_bytes_standard.requirements :=
  Crypto.BlsFpFromBytes.StandardARM64.bls_fp_from_bytes_standard.equal

example {base} (c : Invocation base) (out : Arm64.State) (h : Result c out)
    (valid : inputValue (c.bytes) < modulus) :
    out.readReg64 .x0 = 0 ∧
      (Crypto.BlsFpNeg.ARM64.readWords out.mem (outputRegion c.cpu).base).bytes =
        toLE 48 (Crypto.BlsFpMul.referenceValue (inputValue (c.bytes)) radixSquared) :=
  ⟨h.1.trans (status_valid _ valid), h.2.1.1 _ (reference_valid _ valid)⟩

example {base} (c : Invocation base) (out : Arm64.State) (h : Result c out)
    (invalid : modulus ≤ inputValue (c.bytes)) :
    out.readReg64 .x0 = 10 ∧
      (∀ p, (outputRegion c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p) :=
  ⟨h.1.trans (status_invalid _ invalid), h.2.1.2 (reference_invalid _ invalid)⟩

end Crypto.BlsFpFromBytes.StandardARM64

namespace Crypto.BlsFpFromBytes.StandardX86_64

example : Crypto.Baseline.Stateless.Equal bls_fp_from_bytes_standard.requirements :=
  Crypto.BlsFpFromBytes.StandardX86_64.bls_fp_from_bytes_standard.equal

example {base} (c : AmbientInvocation base) (out : X86.Cpu) (h : AmbientResult c out)
    (valid : inputValue (c.bytes) < modulus) :
    out.regs.get .rax = 0 ∧
      (Crypto.BlsFpMul.X86_64.readLimbs out.mem (outputRegion c.cpu).base).bytes =
        toLE 48 (Crypto.BlsFpMul.referenceValue (inputValue (c.bytes)) radixSquared) :=
  ⟨h.1.trans (status_valid _ valid), h.2.1.1 _ (reference_valid _ valid)⟩

example {base} (c : AmbientInvocation base) (out : X86.Cpu) (h : AmbientResult c out)
    (invalid : modulus ≤ inputValue (c.bytes)) :
    out.regs.get .rax = 10 ∧
      (∀ p, (outputRegion c.cpu).Contains p → out.mem.read p = c.cpu.mem.read p) :=
  ⟨h.1.trans (status_invalid _ invalid), h.2.1.2 (reference_invalid _ invalid)⟩

end Crypto.BlsFpFromBytes.StandardX86_64

namespace Crypto.BlsFpFromBytes.StandardADXX86_64

example : Crypto.Baseline.Stateless.Equal bls_fp_from_bytes_standard.requirements :=
  Crypto.BlsFpFromBytes.StandardADXX86_64.bls_fp_from_bytes_standard.equal

example {base} (c : AmbientInvocation base) (out : X86.Cpu) (h : AmbientResult c out)
    (valid : inputValue (c.bytes) < modulus) :
    out.regs.get .rax = 0 ∧
      (Crypto.BlsFpMul.X86_64.readLimbs out.mem (outputRegion c.cpu).base).bytes =
        toLE 48 (Crypto.BlsFpMul.referenceValue (inputValue (c.bytes)) radixSquared) :=
  ⟨h.1.trans (status_valid _ valid), h.2.1.1 _ (reference_valid _ valid)⟩

example {base} (c : AmbientInvocation base) (out : X86.Cpu) (h : AmbientResult c out)
    (invalid : modulus ≤ inputValue (c.bytes)) :
    out.regs.get .rax = 10 ∧
      (∀ p, (outputRegion c.cpu).Contains p → out.mem.read p = c.cpu.mem.read p) :=
  ⟨h.1.trans (status_invalid _ invalid), h.2.1.2 (reference_invalid _ invalid)⟩

end Crypto.BlsFpFromBytes.StandardADXX86_64

namespace Crypto.BlsFpFromBytes.StandardRISCV64

example : Crypto.Baseline.Stateless.Equal bls_fp_from_bytes_standard.requirements :=
  Crypto.BlsFpFromBytes.StandardRISCV64.bls_fp_from_bytes_standard.equal

example {base} (c : Invocation base) (out : Crypto.RISCV64.CPU) (h : Result c out)
    (valid : inputValue (inputBytes c) < modulus) :
    out.reg 10#5 = 0 ∧
      (Crypto.BlsFpMul.RISCV64.readLimbs out.mem (outputRegion c.cpu).base).bytes =
        toLE 48 (Crypto.BlsFpMul.referenceValue (inputValue (inputBytes c)) radixSquared) :=
  ⟨h.1.trans (status_valid _ valid), h.2.1.1 _ (reference_valid _ valid)⟩

example {base} (c : Invocation base) (out : Crypto.RISCV64.CPU) (h : Result c out)
    (invalid : modulus ≤ inputValue (inputBytes c)) :
    out.reg 10#5 = 10 ∧
      (∀ p, (outputRegion c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p) :=
  ⟨h.1.trans (status_invalid _ invalid), h.2.1.2 (reference_invalid _ invalid)⟩

example {base} (c : Invocation base) (env : c.Environment)
    (seen : List (List Crypto.RISCV64.Access)) (out : EndState) (run : SailExecution c env seen out) :
    Crypto.RISCV64.SailPort.OpSchedule
      Crypto.RISCV64.SailPort.polyInstruction
      Crypto.Poly1305.RISCV64.Op.width
      Crypto.Poly1305.RISCV64.Op.step
      Crypto.Poly1305.RISCV64.Op.accesses
      env.schedule 0 env.machine c.cpu seen out.2 out.1 ∧
    Crypto.RISCV64.SailPort.StateAgrees out.2 out.1 ∧
    Crypto.RISCV64.SailPort.SystemRegistersAgree env.machine out.2 :=
  run

end Crypto.BlsFpFromBytes.StandardRISCV64
