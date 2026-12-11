import Proofs.BlsFpFromBytes64Equal

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

open Crypto.Baseline
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpFromBytes64 (inputAt representative)
open EthLib.Cryptography.Bls.HashToCurve (fpFromBytesL)

namespace Crypto.BlsFpFromBytes64.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.HMACSHA256.ARM64 (savedRegister)

example : Stateless.Equal bls_fp_from_bytes64.requirements := bls_fp_from_bytes64.equal

example {base} (c : Caller base) :
    (input c.cpu).base = c.cpu.readReg64 .x0 ∧ (output c.cpu).base = c.cpu.readReg64 .x1 ∧
    (input c.cpu).bytes = 64 ∧ (output c.cpu).bytes = 48 ∧
    (stack c.cpu).bytes = 272 ∧ specification.stepBound c = 1001 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

example {base} (c : Caller base) (out : State) (r : specification.result c out) :
    out.readReg64 .x0 = 0#64 ∧ out.pc = c.cpu.readReg64 .lr ∧ out.sp = c.cpu.sp ∧ out.status = .Running ∧
    (∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)) ∧
    (out.readReg64 .x18 = c.cpu.readReg64 .x18 ∧ out.vregs = c.cpu.vregs ∧
      out.fpsr = c.cpu.fpsr ∧ out.tpidrEl0 = c.cpu.tpidrEl0) ∧
    (readWords out.mem (output c.cpu).base).value = representative (fpFromBytesL (inputAt c.cpu.mem (input c.cpu).base)) ∧
    (∀ p, (scopeAt base c.cpu).protected p → ¬(scopeAt base c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p) :=
  ⟨r.status, r.pc, r.sp, r.live, r.savedRegs, r.platform, r.value, r.memoryFrame⟩

example {base} (c : Caller base) (env : c.Environment) trace out (run : specification.scheduled c env trace out) :
    LinkedSchedule (imageAt base) env 0 c.cpu trace out := run

end Crypto.BlsFpFromBytes64.ARM64

namespace Crypto.BlsFpFromBytes64.X86_64

open X86
open Crypto.X86_64 (byteView platformState savedReg)
open Crypto.X86_64.Linked (LinkedSchedule)

example : Stateless.Equal bls_fp_from_bytes64.requirements := bls_fp_from_bytes64.equal
example : Stateless.Equal ADX.bls_fp_from_bytes64.requirements := ADX.bls_fp_from_bytes64.equal

example {base profile} (c : Caller profile base) :
    (input c.cpu).base = c.cpu.regs.get .rdi ∧ (output c.cpu).base = c.cpu.regs.get .rsi ∧
    (input c.cpu).bytes = 64 ∧ (output c.cpu).bytes = 48 ∧
    (stack c.cpu).bytes = 264 ∧ (link c.cpu).bytes = 8 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

example {base} (c : Caller .baseline base) : (specification .baseline).stepBound c = 1328 := by
  change traceCount .baseline = 1328
  decide +kernel
example {base} (c : Caller .adx base) : (specification .adx).stepBound c = 884 := by
  change traceCount .adx = 884
  decide +kernel

example {base profile} (c : Caller profile base) (out : Cpu) (r : (specification profile).result c out) :
    out.regs.get .rax = 0#64 ∧ out.rip = c.cpu.mem.readSize .q (link c.cpu).base ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧ out.ms = none ∧ platformState out = platformState c.cpu ∧
    (∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧
    (readWords (byteView out.mem) (output c.cpu).base).value =
      representative (fpFromBytesL (inputAt (byteView c.cpu.mem) (input c.cpu).base)) ∧
    (∀ p, (scopeAt profile base c.cpu).protected p → ¬(scopeAt profile base c.cpu).exclusive p →
      (byteView out.mem).cells p = (byteView c.cpu.mem).cells p) :=
  ⟨r.status, r.pc, r.stack, r.live, r.platform, r.saved, r.value, r.shared⟩

example {base profile} (c : Caller profile base) (env : c.Environment) trace out
    (run : (specification profile).scheduled c env trace out) :
    LinkedSchedule (family profile base) c.authority env 0 c.cpu trace out := run

end Crypto.BlsFpFromBytes64.X86_64

namespace Crypto.BlsFpFromBytes64.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort (Machine StateAgrees SystemRegistersAgree)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)

example : Stateless.Equal bls_fp_from_bytes64.requirements := bls_fp_from_bytes64.equal

example {base} (c : Caller base) :
    (input c.cpu).base = c.cpu.reg 10#5 ∧ (output c.cpu).base = c.cpu.reg 11#5 ∧
    (input c.cpu).bytes = 64 ∧ (output c.cpu).bytes = 48 ∧
    (stack c.cpu).bytes = 336 ∧ specification.stepBound c = 2018 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

example {base} (c : Caller base) (out : CPU × Machine) (r : specification.result c out) :
    out.1.reg 10#5 = 0#64 ∧ out.1.pc = c.cpu.reg 1#5 ∧ out.1.reg 2#5 = c.cpu.reg 2#5 ∧
    (∀ i : Fin 13, out.1.reg (slotReg i.val) = c.cpu.reg (slotReg i.val)) ∧
    (out.1.reg 3#5 = c.cpu.reg 3#5 ∧ out.1.reg 4#5 = c.cpu.reg 4#5) ∧
    (readWords out.1.mem (output c.cpu).base).value = representative (fpFromBytesL (inputAt c.cpu.mem (input c.cpu).base)) ∧
    (∀ p, (scopeAt base c.cpu).protected p → ¬(scopeAt base c.cpu).exclusive p → out.1.mem.cells p = c.cpu.mem.cells p) :=
  ⟨r.status, r.pc, r.stack, r.saved, r.platform, r.value, r.shared⟩

example {base} (c : Caller base) (env : c.Environment) trace (out : CPU × Machine)
    (run : specification.scheduled c env trace out) :
    SailRun env.schedule 0 env.machine c.cpu trace out.2 out.1 ∧
      StateAgrees out.2 out.1 ∧ SystemRegistersAgree env.machine out.2 := run

end Crypto.BlsFpFromBytes64.RISCV64
