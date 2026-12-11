import Proofs.KzgFrNegEqual

open Crypto.Baseline

example (a : Crypto.KzgFrNeg.FieldElement) (canonical : Crypto.KzgFrNeg.Valid a) :
    Crypto.KzgFrNeg.reference a =
      (Crypto.KzgFrNeg.modulus - EthLib.Base.ByteOrder.ofLE a) % Crypto.KzgFrNeg.modulus :=
  Crypto.KzgFrNeg.reference_modular a canonical

example {a out : Crypto.KzgFrNeg.FieldElement} (result : Crypto.KzgFrNeg.Result a out) :
    out = Crypto.KzgFrNeg.referenceBytes a ∧ Crypto.KzgFrNeg.Valid out :=
  ⟨Crypto.KzgFrNeg.result_has_pinned_bytes result, Crypto.KzgFrNeg.result_canonical result⟩

namespace Crypto.KzgFrNeg.ARM64

open Crypto.ARM64.Imported

example : Stateless.Equal kzg_fr_neg.requirements := kzg_fr_neg.equal

example {base} (c : Invocation base) :
    fieldRegion (inputAddr c.cpu) = ⟨c.cpu.readReg64 .x0, 32⟩ ∧
    fieldRegion (resultAddr c.cpu) = ⟨c.cpu.readReg64 .x1, 32⟩ ∧
    specification.stepBound c = 22 := ⟨rfl, rfl, rfl⟩

example {base} (c : Invocation base) (env : c.Environment) events out
    (run : specification.scheduled c env events out) :
    Crypto.Poly1305.ARM64.ScheduledExecution (image base) env 0 c.cpu events out := run

example {base} (c : Invocation base) (out : Arm64.State) (r : specification.result c out) :
    out.readReg64 .x0 = 0 ∧ out.pc = c.cpu.readReg64 .lr ∧ out.status = .Running ∧
    ModeledCPUABI c.cpu out ∧
    Result (input c.cpu).bytes (readWords out.mem (resultAddr c.cpu)).bytes ∧
    (∀ p, (negScope base c.cpu).protected p → ¬(fieldRegion (resultAddr c.cpu)).Contains p →
      out.mem.cells p = c.cpu.mem.cells p) :=
  ⟨r.status, r.returns, r.live, r.abi, r.fieldValue, r.outside⟩

example {base} (c : Invocation base) (env : c.Environment) (fpcr : BitVec 32) :
    ∃ out events, FramedExecution (image base) env modelStep (modelEnvironment env) 0
        ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩ ∧ events.length ≤ 22 ∧ NegResult c out :=
  referenceWithFPCR c env fpcr

end Crypto.KzgFrNeg.ARM64

namespace Crypto.KzgFrNeg.X86_64

open X86
open Crypto.X86_64 (platformState savedReg)

example : Stateless.Equal kzg_fr_neg.requirements := kzg_fr_neg.equal

example {base} (c : Invocation base) :
    fieldRegion (inputAddr c.cpu) = ⟨c.cpu.regs.get .rdi, 32⟩ ∧
    fieldRegion (resultAddr c.cpu) = ⟨c.cpu.regs.get .rsi, 32⟩ ∧
    stackRegion c.cpu = ⟨c.cpu.regs.get .rsp, 8⟩ ∧
    specification.stepBound c = 24 := ⟨rfl, rfl, rfl, rfl⟩

example {base} (c : Invocation base) (env : c.Environment) events out
    (run : specification.scheduled c env events out) :
    ScheduledExecution x86Instructions base c.authority env 0 c.cpu events out := run

example {base} (c : Invocation base) (out : Cpu) (r : specification.result c out) :
    out.regs.get .rax = 0 ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8 ∧ out.ms = none ∧
    (∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧
    platformState out = platformState c.cpu ∧
    Result (input c.cpu).bytes (memoryWords out (resultAddr c.cpu)).bytes ∧
    (∀ p, (callScope base c.cpu).protected p → ¬(fieldRegion (resultAddr c.cpu)).Contains p →
      out.mem.read p = c.cpu.mem.read p) :=
  ⟨r.status, r.returns, r.stack, r.live, r.regs, r.platform, r.fieldValue, r.unchanged⟩

end Crypto.KzgFrNeg.X86_64

namespace Crypto.KzgFrNeg.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.SailPort (Machine StateAgrees SystemRegistersAgree OpSchedule polyInstruction)
open Crypto.Poly1305.RISCV64 (ScheduledExecution Op)

example : Stateless.Equal kzg_fr_neg.requirements := kzg_fr_neg.equal

example {base} (c : Invocation base) :
    fieldRegion (inputAddr c.cpu) = ⟨c.cpu.reg 10#5, 32⟩ ∧
    fieldRegion (resultAddr c.cpu) = ⟨c.cpu.reg 11#5, 32⟩ ∧
    specification.stepBound c = 46 := ⟨rfl, rfl, rfl⟩

example {base} (c : Invocation base) (env : kzg_fr_neg.SailEnvironment c)
    (events : List (List Access)) (out : CPU) (final : Machine)
    (run : kzg_fr_neg.sailTransfer.specification.scheduled c env events (out, final)) :
    ScheduledExecution riscvInstructions base env.legacy.schedule 0 c.cpu program events out ∧
    OpSchedule polyInstruction Op.width Op.step Op.accesses env.legacy.schedule 0
        env.machine c.cpu events final out ∧ StateAgrees final out ∧ SystemRegistersAgree env.machine final :=
  run

example {base} (c : Invocation base) (out : CPU) (r : specification.result c out) :
    out.reg 10#5 = 0 ∧ out.pc = c.cpu.reg 1#5 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧
    (∀ reg ∉ localClobbers, out.reg reg = c.cpu.reg reg) ∧
    Result (input c.cpu).bytes (memoryWords out (resultAddr c.cpu)).bytes ∧
    (∀ p, (callScope base c.cpu).protected p → ¬(fieldRegion (resultAddr c.cpu)).Contains p →
      out.mem.cells p = c.cpu.mem.cells p) :=
  ⟨r.status, r.returnPc, r.saved _ (by decide), r.saved, r.fieldValue, r.outside⟩

end Crypto.KzgFrNeg.RISCV64
