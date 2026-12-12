import Proofs.BlsFp2MulFpStandardEqual

namespace Crypto.BlsFp2MulFpStandard.ARM64

open Crypto.Baseline

example : Stateless.Equal bls_fp2_mul_fp.requirements := bls_fp2_mul_fp.equal

example {base} (c : Call base) :
    (left c.cpu).base = c.cpu.readReg64 .x0 ∧ (right c.cpu).base = c.cpu.readReg64 .x1 ∧
    (dst c.cpu).base = c.cpu.readReg64 .x2 ∧ (left c.cpu).bytes = 96 ∧
    (right c.cpu).bytes = 48 ∧ (dst c.cpu).bytes = 96 ∧ (stack c.cpu).bytes = 80 ∧
    specification.stepBound c = 928 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by change stepCount = 928; decide +kernel⟩

example {base} (c : Call base) (out : Arm64.State) (r : VerifiedResult c out) :
    out.readReg64 .x0 = 0#64 ∧ out.pc = c.cpu.readReg64 .lr ∧ out.sp = c.cpu.sp ∧
    values out.mem (dst c.cpu) = ethlibReference (memInput c.cpu) (scalarInput c.cpu) :=
  ⟨r.native.status, r.native.ret, r.native.stack, r.native.ethlib⟩

end Crypto.BlsFp2MulFpStandard.ARM64

namespace Crypto.BlsFp2MulFpStandard.X86_64

open Crypto.Baseline

example : Stateless.Equal (bls_fp2_mul_fp.requirements false) := bls_fp2_mul_fp.baseline
example : Stateless.Equal (bls_fp2_mul_fp.requirements true) := bls_fp2_mul_fp.accelerated

example : stepCount false = 1237 := by decide +kernel
example : stepCount true = 793 := by decide +kernel

example {sha base} (c : Call sha base) :
    (left c.cpu).base = c.cpu.regs.get .rdi ∧ (right c.cpu).base = c.cpu.regs.get .rsi ∧
    (dst c.cpu).base = c.cpu.regs.get .rdx ∧ (left c.cpu).bytes = 96 ∧
    (right c.cpu).bytes = 48 ∧ (dst c.cpu).bytes = 96 ∧
    (frame c.cpu).bytes = 88 ∧ (outerLink c.cpu).bytes = 8 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

example {sha base} (c : Call sha base) (out : X86.Cpu) (r : VerifiedResult c out) :
    out.regs.get .rax = 0#64 ∧ out.rip = c.cpu.mem.readSize .q (outerLink c.cpu).base ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    coefficientValues out (dst c.cpu) =
      ethlibReference (resultWords c.cpu (left c.cpu))
        (Crypto.BlsFpNeg.X86_64.memoryWords c.cpu (right c.cpu).base).bytes :=
  ⟨r.status, r.returns, r.stack, r.value⟩

end Crypto.BlsFp2MulFpStandard.X86_64

namespace Crypto.BlsFp2MulFpStandard.RISCV64

open Crypto.Baseline
open Crypto.RISCV64.SailPort (StateAgrees SystemRegistersAgree readGpr)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)

example : Stateless.Equal bls_fp2_mul_fp.requirements := bls_fp2_mul_fp.equal

example {base} (c : Call base) :
    (left c.cpu).base = c.cpu.reg 10#5 ∧ (right c.cpu).base = c.cpu.reg 11#5 ∧
    (destination c.cpu).base = c.cpu.reg 12#5 ∧ (left c.cpu).bytes = 96 ∧
    (right c.cpu).bytes = 48 ∧ (destination c.cpu).bytes = 96 ∧
    (totalStack c.cpu).bytes = 112 ∧ specification.stepBound c = 1655 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by change stepCount = 1655; decide +kernel⟩

example {base} (c : Call base) (out : Output) (r : VerifiedResult c out) :
    out.native.reg 10#5 = 0#64 ∧ out.native.pc = c.cpu.reg 1#5 ∧
    out.native.reg 2#5 = c.cpu.reg 2#5 ∧
    coefficientValues out.native (destination c.cpu) =
      ethlibReference (coefficients c.cpu (left c.cpu))
        (Crypto.BlsFpMul.RISCV64.readLimbs c.cpu.mem (right c.cpu).base).bytes ∧
    readGpr out.sail 3#5 = readGpr c.machine 3#5 ∧ readGpr out.sail 4#5 = readGpr c.machine 4#5 :=
  ⟨r.native.status, r.native.returns, r.native.registers 2#5 (by decide),
    r.native.value, r.saved 3#5 (by decide), r.saved 4#5 (by decide)⟩

example {base} (c : Call base) (env : Environment c) trace (out : Output)
    (run : specification.scheduled c env trace out) :
    SailRun env.schedule 0 c.machine c.cpu trace out.sail out.native ∧
    StateAgrees out.sail out.native ∧ SystemRegistersAgree c.machine out.sail :=
  ⟨run.1, run.2.1, run.2.2.1⟩

end Crypto.BlsFp2MulFpStandard.RISCV64
