import Proofs.BlsFpToBytesStandardEqual

open Crypto.BlsFpToBytes (reference)
open Crypto.BlsFpCanonical (decode)
open Crypto.BlsFpNeg (FieldElement modulus)
open EthLib.Base.ByteOrder (ofLE)
open EthLib.Cryptography.Bls (Fp)

example (x : Fp) : (Fp.toBytesBE x).size = 48 := EthLib.Cryptography.Montgomery.toBytesBE_size x

private theorem ethBytes (input : FieldElement) (valid : ofLE input < modulus) :
    reference input = (Fp.toBytesBE (decode input valid)).data.toList := by
  rw [reference, dif_pos valid]

namespace Crypto.BlsFpToBytes.ARM64.StandardCall

example : Crypto.Baseline.Stateless.Equal bls_fp_to_bytes.requirements :=
  bls_fp_to_bytes.equal

example {base} (c : Invocation base) (out : Arm64.State) (h : Result c out)
    (valid : ofLE (Crypto.BlsFpNeg.ARM64.readWords c.cpu.mem (inputRegion c.cpu).base).bytes < modulus) :
    out.readReg64 .x0 = 0 ∧
    (Crypto.BlsFpNeg.ARM64.readWords out.mem (outputRegion c.cpu).base).bytes.toList =
      (Fp.toBytesBE (decode _ valid)).data.toList :=
  ⟨h.statusCode, h.bytes.trans (ethBytes _ valid)⟩

example {base} (c : Invocation base) (env : c.Environment)
    (seen : List Crypto.ARM64.Imported.InstructionObservation) (out : Arm64.State)
    (run : specification.scheduled c env seen out) :
    Crypto.ARM64.Linked.LinkedSchedule (imageAt base) env 0 c.cpu seen out :=
  run

example {base} (c : Invocation base) (out : Arm64.State) (h : Result c out) :
    out.pc = c.cpu.readReg64 .lr ∧
    Crypto.ARM64.Imported.ModeledCPUABI c.cpu out ∧
    ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →
      out.mem.cells p = c.cpu.mem.cells p :=
  ⟨h.returns, h.abi, h.frame⟩

end Crypto.BlsFpToBytes.ARM64.StandardCall

namespace Crypto.BlsFpToBytes.RISCV64.StandardCall

example : Crypto.Baseline.Stateless.Equal bls_fp_to_bytes.requirements :=
  bls_fp_to_bytes.equal

example {base} (c : Invocation base) (out : Crypto.RISCV64.CPU) (h : Result c out)
    (valid : ofLE (Crypto.BlsFpMul.RISCV64.readLimbs c.cpu.mem (inputRegion c.cpu).base).bytes < modulus) :
    out.reg 10#5 = 0 ∧
    (Crypto.BlsFpMul.RISCV64.readLimbs out.mem (outputRegion c.cpu).base).bytes.toList =
      (Fp.toBytesBE (decode _ valid)).data.toList :=
  ⟨h.statusCode, h.bytes.trans (ethBytes _ valid)⟩

example {base} (c : Invocation base) (env : c.Environment)
    (seen : List (List Crypto.RISCV64.Access)) (out : EndState) (run : specification.scheduled c env seen out) :
    Crypto.RISCV64.SailPort.OpSchedule
      Crypto.RISCV64.SailPort.polyInstruction
      Crypto.Poly1305.RISCV64.Op.width
      Crypto.Poly1305.RISCV64.Op.step
      Crypto.Poly1305.RISCV64.Op.accesses
      env.schedule 0 env.machine c.cpu seen out.2 out.1 ∧
    Crypto.RISCV64.SailPort.StateAgrees out.2 out.1 ∧
    Crypto.RISCV64.SailPort.SystemRegistersAgree env.machine out.2 :=
  run

example {base} (c : Invocation base) (out : Crypto.RISCV64.CPU) (h : Result c out) :
    out.pc = c.cpu.reg 1#5 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧
    (∀ i : Fin 13, out.reg (Crypto.BlsFpCanonical.RISCV64.StandardCall.savedReg i) =
      c.cpu.reg (Crypto.BlsFpCanonical.RISCV64.StandardCall.savedReg i)) ∧
    ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →
      out.mem.cells p = c.cpu.mem.cells p :=
  ⟨h.pc, h.stack, h.saved, h.frame⟩

end Crypto.BlsFpToBytes.RISCV64.StandardCall

namespace Crypto.BlsFpToBytes.X86_64.StandardCall

example : Crypto.Baseline.Stateless.Equal bls_fp_to_bytes.requirements :=
  bls_fp_to_bytes.equal

example {base} (c : AmbientInvocation base) (out : X86.Cpu) (h : AmbientResult c out)
    (valid : ofLE (Crypto.BlsFpMul.X86_64.readLimbs c.cpu.mem (inputRegion c.cpu).base).bytes < modulus) :
    out.regs.get .rax = 0 ∧
    (Crypto.BlsFpMul.X86_64.readLimbs out.mem (outputRegion c.cpu).base).bytes.toList =
      (Fp.toBytesBE (decode _ valid)).data.toList :=
  ⟨h.statusCode, h.bytes.trans (ethBytes _ valid)⟩

example {base} (c : AmbientInvocation base) (env : c.Environment)
    (seen : List Crypto.X86_64.Event) (out : X86.Cpu)
    (run : specification.scheduled c env seen out) :
    Crypto.X86_64.Linked.LinkedSchedule (family base) c.authority env 0 c.cpu seen out :=
  run

example {base} (c : AmbientInvocation base) (out : X86.Cpu) (h : AmbientResult c out) :
    out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧ out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    Crypto.X86_64.platformState out = Crypto.X86_64.platformState c.cpu ∧
    ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →
      out.mem.read p = c.cpu.mem.read p :=
  ⟨h.pc, h.stack, h.platform, h.frame⟩

end Crypto.BlsFpToBytes.X86_64.StandardCall

namespace Crypto.BlsFpToBytes.X86_64.ADX

example : Crypto.Baseline.Stateless.Equal bls_fp_to_bytes.requirements :=
  bls_fp_to_bytes.equal

example {base} (c : AmbientInvocation base) (out : X86.Cpu) (h : AmbientResult c out)
    (valid : ofLE (Crypto.BlsFpMul.X86_64.readLimbs c.cpu.mem (inputRegion c.cpu).base).bytes < modulus) :
    out.regs.get .rax = 0 ∧
    (Crypto.BlsFpMul.X86_64.readLimbs out.mem (outputRegion c.cpu).base).bytes.toList =
      (Fp.toBytesBE (decode _ valid)).data.toList :=
  ⟨h.statusCode, h.bytes.trans (ethBytes _ valid)⟩

example {base} (c : AmbientInvocation base) (env : c.Environment)
    (seen : List Crypto.X86_64.Event) (out : X86.Cpu)
    (run : specification.scheduled c env seen out) :
    Crypto.X86_64.Linked.LinkedSchedule (family base) c.authority env 0 c.cpu seen out :=
  run

example {base} (c : AmbientInvocation base) (out : X86.Cpu) (h : AmbientResult c out) :
    out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧ out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    Crypto.X86_64.platformState out = Crypto.X86_64.platformState c.cpu ∧
    ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →
      out.mem.read p = c.cpu.mem.read p :=
  ⟨h.pc, h.stack, h.platform, h.frame⟩

end Crypto.BlsFpToBytes.X86_64.ADX
