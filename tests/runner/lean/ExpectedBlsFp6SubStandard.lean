import Proofs.BlsFp6SubStandardEqual

namespace Crypto.BlsFp6SubStandard.ARM64

open Crypto.Baseline

example : Stateless.Equal bls_fp6_sub.requirements := bls_fp6_sub.equal

example {base} (c : Call base) :
    (left c.cpu).base = c.cpu.readReg64 .x0 ∧ (right c.cpu).base = c.cpu.readReg64 .x1 ∧
    (dst c.cpu).base = c.cpu.readReg64 .x2 ∧ (left c.cpu).bytes = 288 ∧
    (right c.cpu).bytes = 288 ∧ (dst c.cpu).bytes = 288 ∧ (frame c.cpu).bytes = 96 ∧
    specification.stepBound c = 296 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by change stepCount = 296; decide +kernel⟩

example {base} (c : Call base) (out : Arm64.State) (r : VerifiedResult c out) :
    out.readReg64 .x0 = 0#64 ∧ out.pc = c.cpu.readReg64 .lr ∧ out.sp = c.cpu.sp ∧
    (coefficients out.mem (dst c.cpu)).values =
      ethlibReference (coefficients c.cpu.mem (left c.cpu)).bytes (coefficients c.cpu.mem (right c.cpu)).bytes ∧
    out.readReg64 (.gpr 18#5) = c.cpu.readReg64 (.gpr 18#5) ∧ out.vregs = c.cpu.vregs ∧
    out.fpsr = c.cpu.fpsr ∧ out.tpidrEl0 = c.cpu.tpidrEl0 :=
  ⟨r.native.status, r.native.ret, r.native.stack, r.native.ethlib,
    r.native.preserved.regs 18#5 (by decide), r.native.preserved.vectors,
    r.native.preserved.fpsr, r.native.preserved.threadPointer⟩

example {base} (c : Call base) (env : c.Environment) trace out (fpcr : BitVec 32)
    (run : specification.scheduled c env trace out) :
    FramedSchedule base env framedStep (framedAmbient env) 0 ⟨c.cpu, fpcr⟩ trace ⟨out, fpcr⟩ :=
  run.2.1 fpcr

end Crypto.BlsFp6SubStandard.ARM64

namespace Crypto.BlsFp6SubStandard.X86_64

open Crypto.Baseline

example : Stateless.Equal (bls_fp6_sub.requirements false) := bls_fp6_sub.baseline
example : Stateless.Equal (bls_fp6_sub.requirements true) := bls_fp6_sub.accelerated

example {sha base} (c : Call sha base) :
    (left c.cpu).base = c.cpu.regs.get .rdi ∧ (right c.cpu).base = c.cpu.regs.get .rsi ∧
    (dst c.cpu).base = c.cpu.regs.get .rdx ∧ (left c.cpu).bytes = 288 ∧
    (right c.cpu).bytes = 288 ∧ (dst c.cpu).bytes = 288 ∧
    (frame c.cpu).bytes = 64 ∧ (outerLink c.cpu).bytes = 8 ∧
    (specification sha).stepBound c = 382 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by change stepCount = 382; decide +kernel⟩

example {sha base} (c : Call sha base) (out : X86.Cpu) (r : VerifiedResult c out) :
    out.regs.get .rax = 0#64 ∧ out.rip = c.cpu.mem.readSize .q (outerLink c.cpu).base ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    (coefficients out (dst c.cpu)).values =
      ethlibReference (coefficients c.cpu (left c.cpu)).bytes (coefficients c.cpu (right c.cpu)).bytes ∧
    Crypto.X86_64.platformState out = Crypto.X86_64.platformState c.cpu :=
  ⟨r.status, r.returns, r.stack, r.value, r.platform⟩

end Crypto.BlsFp6SubStandard.X86_64

namespace Crypto.BlsFp6SubStandard.RISCV64

open Crypto.Baseline
open Crypto.RISCV64.SailPort (StateAgrees SystemRegistersAgree readGpr)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)

example : Stateless.Equal bls_fp6_sub.requirements := bls_fp6_sub.equal

example {base} (c : Call base) :
    (left c.cpu).base = c.cpu.reg 10#5 ∧ (right c.cpu).base = c.cpu.reg 11#5 ∧
    (destination c.cpu).base = c.cpu.reg 12#5 ∧ (left c.cpu).bytes = 288 ∧
    (right c.cpu).bytes = 288 ∧ (destination c.cpu).bytes = 288 ∧
    (stack c.cpu).bytes = 64 ∧ specification.stepBound c = 686 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by change stepCount = 686; decide +kernel⟩

example {base} (c : Call base) (out : Output) (r : VerifiedResult c out) :
    out.native.reg 10#5 = 0#64 ∧ out.native.pc = c.cpu.reg 1#5 ∧ out.native.reg 2#5 = c.cpu.reg 2#5 ∧
    (coefficients out.native (destination c.cpu)).values =
      ethlibReference (coefficients c.cpu (left c.cpu)).bytes (coefficients c.cpu (right c.cpu)).bytes ∧
    readGpr out.sail 3#5 = readGpr c.machine 3#5 ∧ readGpr out.sail 4#5 = readGpr c.machine 4#5 :=
  ⟨r.native.status, r.native.pc, r.native.registers 2#5 (by decide),
    r.native.value, r.saved 3#5 (by decide), r.saved 4#5 (by decide)⟩

example {base} (c : Call base) (env : Environment c) trace (out : Output)
    (run : specification.scheduled c env trace out) :
    SailRun env.schedule 0 c.machine c.cpu trace out.sail out.native ∧
    StateAgrees out.sail out.native ∧ SystemRegistersAgree c.machine out.sail :=
  ⟨run.1, run.2.1, run.2.2.1⟩

end Crypto.BlsFp6SubStandard.RISCV64
