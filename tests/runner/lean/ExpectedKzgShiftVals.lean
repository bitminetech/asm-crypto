import Proofs.KzgShiftVals

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

namespace Crypto.Kzg.ShiftVals

open Crypto.Baseline
open EthLib.Base.ByteOrder (toLE)
open EthLib.Cryptography.Kzg (shiftVals)
open Crypto.Kzg.FrSub (ScalarBytes)

example : Stateless.Equal ARM64.specification.requirements := ARM64.kzg_shift_vals.equal
example : Stateless.Equal X86_64.specification.requirements := X86_64.kzg_shift_vals.equal
example : Stateless.Equal RISCV64.specification.requirements := RISCV64.kzg_shift_vals.equal

example (values : Array ScalarBytes) (factor : ScalarBytes) :
    reference values factor =
      (shiftVals (values.map Crypto.Kzg.FrInverse.decode) (Crypto.Kzg.FrInverse.decode factor)).map
        Crypto.Kzg.FrInverse.encode := rfl

namespace ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment)

example {base : Word} (c : Invocation base) :
    c.cpu.mem.read64 (c.cpu.readReg64 .x1) = BitVec.ofNat 64 c.n ∧
    specification.stepBound c = 459 * c.n + 29 := ⟨c.count, rfl⟩

example {base : Word} (c : Invocation base) (out : State) (h : specification.result c out) :
    (∀ i < c.n,
      let input : Array ScalarBytes := Array.ofFn (fun j : Fin c.n =>
        toLE 32 (readLimbs c.cpu.mem (c.cpu.readReg64 .x0 + BitVec.ofNat 64 (32 * j.val))).value)
      let factor := toLE 32 (readLimbs c.cpu.mem (c.cpu.readReg64 .x2)).value
      (reference input factor)[i]? = some (toLE 32
        (readLimbs out.mem (c.cpu.readReg64 .x0 + BitVec.ofNat 64 (32 * i))).value)) ∧
    out.readReg64 .x0 = 0#64 ∧ out.pc = c.cpu.readReg64 .lr ∧ out.sp = c.cpu.sp ∧
    out.readReg64 .x18 = c.cpu.readReg64 .x18 ∧ out.vregs = c.cpu.vregs ∧
    out.fpsr = c.cpu.fpsr ∧ out.tpidrEl0 = c.cpu.tpidrEl0 ∧ out.status = .Running := by
  refine ⟨?_, h.machine.zero, h.machine.pc, h.machine.abi.stack, h.machine.abi.x18_to_x30 18 (by decide),
    h.machine.abi.vectors, h.machine.abi.fpsr, h.machine.abi.threadPointer, h.machine.live⟩
  intro i fit
  simpa only [inputArray, Array.map_ofFn, inputResidue, factorResidue, scalarArea, factorArea, valueArea]
    using h.byteAgreement i fit

example {base : Word} (c : Invocation base) (env : c.Environment) :
    ∃ out trace, FramedSchedule (imageAt base) env.memory modelStep (modelEnvironment env.memory) 0
      ⟨c.cpu, env.fpcr⟩ trace ⟨out, env.fpcr⟩ ∧ trace.length ≤ 459 * c.n + 29 ∧ ReferenceResult c out :=
  kzg_shift_vals.fpcr_preserved c env

end ARM64

namespace X86_64

open X86
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.X86_64 (savedReg)

example {base : Val} (c : Entry base) :
    c.cpu.mem.readSize .q (c.cpu.regs.get .rsi) = BitVec.ofNat 64 c.n ∧
    specification.stepBound c = (25 + 2 * Crypto.Kzg.FrMul.X86_64.program.length) * c.n + 32 :=
  ⟨c.count, rfl⟩

example {base : Val} (c : Entry base) (out : Cpu) (h : specification.result c out) :
    (∀ i < c.n,
      let input : Array ScalarBytes := Array.ofFn (fun j : Fin c.n =>
        toLE 32 (readLimbs c.cpu.mem (c.cpu.regs.get .rdi + BitVec.ofNat 64 (32 * j.val))).value)
      let factor := toLE 32 (readLimbs c.cpu.mem (c.cpu.regs.get .rdx)).value
      (reference input factor)[i]? = some (toLE 32
        (readLimbs out.mem (c.cpu.regs.get .rdi + BitVec.ofNat 64 (32 * i))).value)) ∧
    out.regs.get .rax = 0#64 ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧ out.ms = none ∧
    (∀ j : Fin 6, out.regs.get (savedReg j) = c.cpu.regs.get (savedReg j)) ∧
    (out.fsBase, out.gsBase, out.xmm.set .x0 0#128, out.mxcsr, out.mmx, out.flags.df) =
      (c.cpu.fsBase, c.cpu.gsBase, c.cpu.xmm.set .x0 0#128, c.cpu.mxcsr, c.cpu.mmx, c.cpu.flags.df) := by
  refine ⟨?_, h.status, h.pc, h.stack, h.live, h.saved, h.platform⟩
  intro i fit
  have bytes := h.byteAgreement i fit
  simp only [inputArray, Array.map_ofFn, inputResidue, factorResidue, scalarArea, factorArea, valueArea] at bytes
  exact bytes

end X86_64

namespace RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Kzg.ShiftVals.RISCV64.Frame (savedReg)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.RISCV64.SailPort (Machine StateAgrees SystemRegistersAgree readGpr)

example {base : Addr} (c : Invocation base) :
    c.cpu.mem.read64 (c.cpu.reg 11#5) = BitVec.ofNat 64 c.n ∧
    specification.stepBound c = (68 + 2 * Crypto.Kzg.FrMul.RISCV64.program.length) * c.n + 63 :=
  ⟨c.count, rfl⟩

example {base : Addr} (c : Invocation base) (out : CPU) (final : Machine)
    (h : specification.result c (out, final)) :
    (∀ i < c.n,
      let input : Array ScalarBytes := Array.ofFn (fun j : Fin c.n =>
        toLE 32 (readLimbs c.cpu.mem (c.cpu.reg 10#5 + BitVec.ofNat 64 (32 * j.val))).value)
      let factor := toLE 32 (readLimbs c.cpu.mem (c.cpu.reg 12#5)).value
      (reference input factor)[i]? = some (toLE 32
        (readLimbs out.mem (c.cpu.reg 10#5 + BitVec.ofNat 64 (32 * i))).value)) ∧
    out.reg 10#5 = 0#64 ∧ out.pc = c.cpu.reg 1#5 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧
    (∀ j : Fin 13, out.reg (savedReg j) = c.cpu.reg (savedReg j)) ∧
    out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5 := by
  refine ⟨?_, h.zero, h.pc, h.stack, h.saved, h.fixed _ (by decide), h.fixed _ (by decide)⟩
  intro i fit
  simpa only [inputArray, Array.map_ofFn, inputResidue, factorResidue, scalarArea, factorArea, valueArea]
    using h.byteAgreement i fit

example {base : Addr} {c : Invocation base} (env : c.Environment)
    (events : List specification.Event) (out : CPU) (final : Machine)
    (run : specification.scheduled c env events (out, final))
    (result : specification.result c (out, final)) :
    StateAgrees final out ∧ SystemRegistersAgree env.machine final ∧
      readGpr final 3#5 = readGpr env.machine 3#5 ∧ readGpr final 4#5 = readGpr env.machine 4#5 := by
  have agreement := run.2.1
  refine ⟨agreement, run.2.2, ?_, ?_⟩
  · rw [agreement.regs.gprs, env.initial.regs.gprs, result.fixed _ (by decide)]
  · rw [agreement.regs.gprs, env.initial.regs.gprs, result.fixed _ (by decide)]

end RISCV64
end Crypto.Kzg.ShiftVals
