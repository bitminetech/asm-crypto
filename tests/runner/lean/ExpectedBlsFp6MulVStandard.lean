import Proofs.BlsFp6MulVStandardEqual

open Crypto.Baseline
open Crypto.BlsFp6Neg (fullRegion readFp6)
open Crypto.BlsFp6Mul (fromFp6 toFp6)
open EthLib.Cryptography.Bls (Fp6)

namespace Crypto.BlsFp6MulVStandard.ARM64

open Crypto.BlsFp2MulNrStandard.ARM64 (framedStep framedAmbient)
open Crypto.HMACSHA256.ARM64 (savedRegister)

example : Stateless.Equal bls_fp6_mul_v.requirements := bls_fp6_mul_v.equal

example {base} (c : Call base) :
    (fullRegion (input c.cpu)).base = c.cpu.readReg64 .x0 ∧
    (fullRegion (output c.cpu)).base = c.cpu.readReg64 .x1 ∧
    (fullRegion (input c.cpu)).bytes = 288 ∧ (fullRegion (output c.cpu)).bytes = 288 ∧
    (stack c.cpu).base = c.cpu.sp - 240#64 ∧ (stack c.cpu).bytes = 240 ∧ specification.stepBound c = 158 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

example {base} (c : Call base) (out : Arm64.State) (r : specification.result c out) :
    (readFp6 out.mem (c.cpu.readReg64 .x1)).values =
      fromFp6 (Fp6.mulByV (toFp6 (readFp6 c.cpu.mem (c.cpu.readReg64 .x0)).bytes)) ∧
    (readFp6 out.mem (c.cpu.readReg64 .x1)).canonical ∧
    decodeFp6 (readFp6 out.mem (c.cpu.readReg64 .x1)).values =
      multiplyByV (readFp6 c.cpu.mem (c.cpu.readReg64 .x0)).values ∧
    out.readReg64 .x0 = 0#64 ∧ out.pc = c.cpu.readReg64 .lr ∧ out.sp = c.cpu.sp ∧
    (∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)) ∧
    out.readReg64 .x18 = c.cpu.readReg64 .x18 ∧
    out.vregs = c.cpu.vregs ∧ out.fpsr = c.cpu.fpsr ∧ out.tpidrEl0 = c.cpu.tpidrEl0 :=
  ⟨r.ethlib, r.canonical, r.decoded, r.status, r.ret, r.stack, r.saved,
    r.platform.regs 18#5 (by decide), r.platform.vectors, r.platform.fpsr, r.platform.threadPointer⟩

example {base} (c : Call base) (env : c.Environment) trace out (fpcr : BitVec 32)
    (run : specification.scheduled c env trace out) :
    FramedSchedule c.cpu.pc env framedStep (framedAmbient env) 0 ⟨c.cpu, fpcr⟩ trace ⟨out, fpcr⟩ :=
  run.2.1 fpcr

end Crypto.BlsFp6MulVStandard.ARM64

namespace Crypto.BlsFp6MulVStandard.X86_64

open Crypto.X86_64 (byteView platformState savedReg)

example : Stateless.Equal (bls_fp6_mul_v.requirements false) := bls_fp6_mul_v.baseline
example : Stateless.Equal (bls_fp6_mul_v.requirements true) := bls_fp6_mul_v.accelerated

example {sha base} (c : Call sha base) :
    (fullRegion (input c.cpu)).base = c.cpu.regs.get .rdi ∧
    (fullRegion (output c.cpu)).base = c.cpu.regs.get .rsi ∧
    (fullRegion (input c.cpu)).bytes = 288 ∧ (fullRegion (output c.cpu)).bytes = 288 ∧
    (stack c.cpu).base = c.cpu.regs.get .rsp - 192#64 ∧ (stack c.cpu).bytes = 192 ∧
    (outerLink c.cpu).base = c.cpu.regs.get .rsp ∧ (outerLink c.cpu).bytes = 8 ∧
    (specification sha).stepBound c = 284 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by change stepCount = 284; decide +kernel⟩

example {sha base} (c : Call sha base) (out : X86.Cpu) (r : (specification sha).result c out) :
    (readFp6 (byteView out.mem) (c.cpu.regs.get .rsi)).values =
      fromFp6 (Fp6.mulByV (toFp6 (readFp6 (byteView c.cpu.mem) (c.cpu.regs.get .rdi)).bytes)) ∧
    (readFp6 (byteView out.mem) (c.cpu.regs.get .rsi)).canonical ∧
    decodeFp6 (readFp6 (byteView out.mem) (c.cpu.regs.get .rsi)).values =
      multiplyByV (readFp6 (byteView c.cpu.mem) (c.cpu.regs.get .rdi)).values ∧
    out.regs.get .rax = 0#64 ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    (∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧
    platformState out = platformState c.cpu :=
  ⟨r.value, r.canonical, r.decoded, r.status, r.returns, r.stack, r.saved, r.platform⟩

end Crypto.BlsFp6MulVStandard.X86_64

namespace Crypto.BlsFp6MulVStandard.RISCV64

open Crypto.RISCV64.SailPort (StateAgrees SystemRegistersAgree readGpr)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

example : Stateless.Equal bls_fp6_mul_v.requirements := bls_fp6_mul_v.equal

example {base} (c : Call base) :
    (fullRegion (input c.cpu)).base = c.cpu.reg 10#5 ∧
    (fullRegion (output c.cpu)).base = c.cpu.reg 11#5 ∧
    (fullRegion (input c.cpu)).bytes = 288 ∧ (fullRegion (output c.cpu)).bytes = 288 ∧
    (stack c.cpu).base = c.cpu.reg 2#5 - 240#64 ∧ (stack c.cpu).bytes = 240 ∧ specification.stepBound c = 515 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, by change stepCount = 515; decide +kernel⟩

example {base} (c : Call base) (out : Output) (r : specification.result c out) :
    (readFp6 out.native.mem (c.cpu.reg 11#5)).values =
      fromFp6 (Fp6.mulByV (toFp6 (readFp6 c.cpu.mem (c.cpu.reg 10#5)).bytes)) ∧
    (readFp6 out.native.mem (c.cpu.reg 11#5)).canonical ∧
    decodeFp6 (readFp6 out.native.mem (c.cpu.reg 11#5)).values =
      multiplyByV (readFp6 c.cpu.mem (c.cpu.reg 10#5)).values ∧
    out.native.reg 10#5 = 0#64 ∧ out.native.pc = c.cpu.reg 1#5 ∧ out.native.reg 2#5 = c.cpu.reg 2#5 ∧
    (∀ i : Fin 13, out.native.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register) ∧
    readGpr out.sail 3#5 = readGpr c.machine 3#5 ∧ readGpr out.sail 4#5 = readGpr c.machine 4#5 :=
  ⟨r.native.value, r.native.canonical, r.native.decoded, r.native.status, r.native.returnPC, r.native.stack,
    r.native.saved, r.preservedSail 3#5 (.inl rfl), r.preservedSail 4#5 (.inr rfl)⟩

example {base} (c : Call base) (env : Environment c) trace (out : Output)
    (run : specification.scheduled c env trace out) :
    SailRun env.schedule 0 c.machine c.cpu trace out.sail out.native ∧
    StateAgrees out.sail out.native ∧ SystemRegistersAgree c.machine out.sail :=
  ⟨run.1, run.2.2.1, run.2.2.2.1⟩

end Crypto.BlsFp6MulVStandard.RISCV64
