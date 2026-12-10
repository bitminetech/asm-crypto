import Proofs.BlsFpSignBitStandardEqual

open Crypto.BlsFpSignBit (reference)
open Crypto.BlsFpCanonical (decode)
open Crypto.BlsFpNeg (FieldElement modulus)
open EthLib.Base.ByteOrder (ofLE)
open EthLib.Cryptography.Bls (Fp)

private theorem ethSign (input : FieldElement) (valid : ofLE input < modulus) :
    reference input = BitVec.ofNat 64 (Fp.signBit (decode input valid)).toNat := by
  rw [reference, dif_pos valid]

namespace Crypto.BlsFpSignBit.ARM64.StandardCall

example : Crypto.Baseline.Stateless.Equal bls_fp_sign_bit_standard.requirements :=
  bls_fp_sign_bit_standard.equal

example {base} (c : Invocation base) (out : Arm64.State) (h : Result c out)
    (valid : ofLE (Crypto.BlsFpNeg.ARM64.readWords c.cpu.mem (inputRegion c.cpu).base).bytes < modulus) :
    out.readReg64 .x0 = 0 ∧
    out.mem.read64 (outputRegion c.cpu).base =
      BitVec.ofNat 64 (Fp.signBit (decode _ valid)).toNat :=
  ⟨h.statusCode, h.value.trans (ethSign _ valid)⟩

example {base} (c : Invocation base) (env : c.Environment)
    (seen : List Crypto.ARM64.Imported.InstructionObservation) (out : Arm64.State)
    (run : specification.scheduled c env seen out) :
    Crypto.ARM64.Linked.LinkedSchedule (imageAt base) env 0 c.cpu seen out :=
  run

end Crypto.BlsFpSignBit.ARM64.StandardCall

namespace Crypto.BlsFpSignBit.RISCV64.StandardCall

example : Crypto.Baseline.Stateless.Equal bls_fp_sign_bit_standard.requirements :=
  bls_fp_sign_bit_standard.equal

example {base} (c : Invocation base) (out : Crypto.RISCV64.CPU) (h : Result c out)
    (valid : ofLE (Crypto.BlsFpMul.RISCV64.readLimbs c.cpu.mem (inputRegion c.cpu).base).bytes < modulus) :
    out.reg 10#5 = 0 ∧
    out.mem.read64 (outputRegion c.cpu).base =
      BitVec.ofNat 64 (Fp.signBit (decode _ valid)).toNat :=
  ⟨h.status, h.word.trans (ethSign _ valid)⟩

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

end Crypto.BlsFpSignBit.RISCV64.StandardCall

namespace Crypto.BlsFpSignBit.X86_64.StandardCall

example : Crypto.Baseline.Stateless.Equal bls_fp_sign_bit_standard.requirements :=
  bls_fp_sign_bit_standard.equal

example {base} (c : AmbientInvocation base) (out : X86.Cpu) (h : AmbientResult c out)
    (valid : ofLE (Crypto.BlsFpMul.X86_64.StandardCall.readLimbs c.cpu.mem (inputRegion c.cpu).base).bytes < modulus) :
    out.regs.get .rax = 0 ∧
    out.mem.readSize .q (outputRegion c.cpu).base =
      BitVec.ofNat 64 (Fp.signBit (decode _ valid)).toNat :=
  ⟨h.status, h.word.trans (ethSign _ valid)⟩

example {base} (c : AmbientInvocation base) (env : c.Environment)
    (seen : List Crypto.X86_64.Event) (out : X86.Cpu)
    (run : specification.scheduled c env seen out) :
    Crypto.X86_64.Linked.LinkedSchedule (family base) c.authority env 0 c.cpu seen out :=
  run

end Crypto.BlsFpSignBit.X86_64.StandardCall

namespace Crypto.BlsFpSignBit.X86_64.ADX

example : Crypto.Baseline.Stateless.Equal bls_fp_sign_bit_adx.requirements :=
  bls_fp_sign_bit_adx.equal

example {base} (c : AmbientInvocation base) (out : X86.Cpu) (h : AmbientResult c out)
    (valid : ofLE (Crypto.BlsFpMul.X86_64.ADX.readLimbs c.cpu.mem (inputRegion c.cpu).base).bytes < modulus) :
    out.regs.get .rax = 0 ∧
    out.mem.readSize .q (outputRegion c.cpu).base =
      BitVec.ofNat 64 (Fp.signBit (decode _ valid)).toNat :=
  ⟨h.status, h.word.trans (ethSign _ valid)⟩

example {base} (c : AmbientInvocation base) (env : c.Environment)
    (seen : List Crypto.X86_64.Event) (out : X86.Cpu)
    (run : specification.scheduled c env seen out) :
    Crypto.X86_64.Linked.LinkedSchedule (family base) c.authority env 0 c.cpu seen out :=
  run

end Crypto.BlsFpSignBit.X86_64.ADX
