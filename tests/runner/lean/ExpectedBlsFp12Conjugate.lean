import Proofs.BlsFp12ConjugateEqual

set_option maxRecDepth 24000

open Crypto.Baseline
open Crypto.BlsFp12Conjugate
open EthLib.Cryptography.Bls (Fp12)

example (a : Element) :
    ethlibReference a = Crypto.BlsFp12Mul.fromFp12 (Fp12.conjugate (Crypto.BlsFp12Mul.toFp12 a)) := rfl

namespace Crypto.BlsFp12Conjugate.ARM64
example : Stateless.Equal bls_fp12_conjugate.requirements := bls_fp12_conjugate.equal

example {base} (c : AmbientInvocation base) :
    sourceAddr c.cpu = c.cpu.readReg64 .x0 ∧ targetAddr c.cpu = c.cpu.readReg64 .x1 ∧
    (whole (sourceAddr c.cpu)).bytes = 576 ∧ (whole (targetAddr c.cpu)).bytes = 576 ∧
    (frameRegion c.cpu).bytes = 96 ∧ specification.stepBound c = 233 :=
  ⟨rfl, rfl, rfl, rfl, rfl, stepBound_value⟩

example {base} (c : AmbientInvocation base) (out : Arm64.State) (r : Result c out) :
    out.readReg64 .x0 = 0#64 ∧
    readLimbs out.mem (targetAddr c.cpu) = conjugated (readLimbs c.cpu.mem (sourceAddr c.cpu)) ∧
    (readLimbs out.mem (targetAddr c.cpu)).canonical ∧
    (readLimbs out.mem (targetAddr c.cpu)).values = ethlibReference (readLimbs c.cpu.mem (sourceAddr c.cpu)).bytes ∧
    (whole (targetAddr c.cpu)).Disjoint (whole (sourceAddr c.cpu)) ∧
    out.pc = c.cpu.readReg64 .lr ∧ out.sp = c.cpu.sp ∧ Platform c.cpu out :=
  ⟨r.statusCode, r.exactWords, r.canonical, r.value, c.separate, r.returns, r.stack, r.platform⟩

example {base} (c : AmbientInvocation base) (env : c.Environment) trace out
    (run : specification.scheduled c env trace out) :
    Crypto.ARM64.Linked.LinkedSchedule (linkedImage base) env 0 c.cpu trace out ∧
      ∃ serial, Crypto.ARM64.Linked.LinkedExecution (linkedImage base) c.cpu trace serial ∧
        ∀ p, ¬(scopeAt base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p :=
  run
end Crypto.BlsFp12Conjugate.ARM64

namespace Crypto.BlsFp12Conjugate.X86_64
open Crypto.X86_64 (byteView)

example : Stateless.Equal bls_fp12_conjugate.requirements := bls_fp12_conjugate.equal

example {base} (c : Invocation base) :
    input c.cpu = c.cpu.regs.get .rdi ∧ output c.cpu = c.cpu.regs.get .rsi ∧
    (whole (input c.cpu)).bytes = 576 ∧ (whole (output c.cpu)).bytes = 576 ∧
    (stack c.cpu).bytes = 192 ∧ (outerLink c.cpu).bytes = 8 ∧ specification.stepBound c = 483 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

example {base} (c : Invocation base) (out : X86.Cpu) (r : Result c out) :
    out.regs.get .rax = 0#64 ∧
    readLimbs (byteView out.mem) (output c.cpu) = conjugated (readLimbs (byteView c.cpu.mem) (input c.cpu)) ∧
    (readLimbs (byteView out.mem) (output c.cpu)).canonical ∧
    (readLimbs (byteView out.mem) (output c.cpu)).values = ethlibReference (readLimbs (byteView c.cpu.mem) (input c.cpu)).bytes ∧
    (whole (output c.cpu)).Disjoint (whole (input c.cpu)) ∧
    out.rip = c.cpu.mem.readSize .q (outerLink c.cpu).base ∧ out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 :=
  ⟨r.statusCode, r.exactWords, r.canonical, r.value, c.boundary.separate, r.returns, r.stack⟩

example {base} (c : Invocation base) (env : c.Environment) trace out
    (run : specification.scheduled c env trace out) :
    ScheduledPath c.cpu c.borrowed env 0 c.cpu trace out ∧
      ∃ serial, Path c.cpu c.borrowed c.cpu trace serial ∧
        ∀ p, ¬(scopeAt c.cpu).exclusive p → serial.mem.read p = c.cpu.mem.read p :=
  run
end Crypto.BlsFp12Conjugate.X86_64

namespace Crypto.BlsFp12Conjugate.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort (Machine StateAgrees SystemRegistersAgree)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)

example : Stateless.Equal bls_fp12_conjugate.requirements := bls_fp12_conjugate.equal

example {base} (c : AmbientInvocation base) :
    input c.cpu = c.cpu.reg 10#5 ∧ output c.cpu = c.cpu.reg 11#5 ∧
    (left c.cpu).bytes = 576 ∧ (destination c.cpu).bytes = 576 ∧
    (stack c.cpu).bytes = 336 ∧ sailTransfer.specification.stepBound c = 818 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

example {base} (c : AmbientInvocation base) (out : CPU) (r : Result c out) :
    out.reg 10#5 = 0#64 ∧ readLimbs out.mem (output c.cpu) = conjugated (readLimbs c.cpu.mem (input c.cpu)) ∧
    (readLimbs out.mem (output c.cpu)).canonical ∧
    (readLimbs out.mem (output c.cpu)).values = ethlibReference (readLimbs c.cpu.mem (input c.cpu)).bytes ∧
    (destination c.cpu).Disjoint (left c.cpu) ∧
    out.pc = c.cpu.reg 1#5 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧ Crypto.BlsFp6NegStandard.RISCV64.Fixed c.cpu out :=
  ⟨r.statusCode, r.exactWords, r.canonical, r.fieldValue, c.boundary.separate, r.returns, r.stack, r.fixed⟩

example {base} (c : AmbientInvocation base) (env : SailEnvironment c) trace (out : CPU × Machine)
    (run : sailTransfer.specification.scheduled c env trace out) :
    SailRun env.legacy.schedule 0 env.machine c.cpu trace out.2 out.1 ∧
      StateAgrees out.2 out.1 ∧ SystemRegistersAgree env.machine out.2 :=
  run.2

end Crypto.BlsFp12Conjugate.RISCV64
