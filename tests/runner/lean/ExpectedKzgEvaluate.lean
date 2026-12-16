import Proofs.KzgEvaluateEqual
import Proofs.KzgEvaluate.ARMFPCR

set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

open Crypto.Kzg.Evaluate
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue decodeValue)
open EthLib.Cryptography.Kzg (evaluatePolynomialInEvaluationForm)

example (z : Nat) (poly : List Nat) :
    reference z poly = (evaluatePolynomialInEvaluationForm (poly.map decodeValue).toArray
      (decodeValue z)).map encodeValue := rfl

namespace Crypto.Kzg.Evaluate.ARM64

example : Crypto.Baseline.Stateless.Equal kzg_evaluate.requirements := kzg_evaluate.equal

example {base} (c : Call base) : (layoutAt c.cpu).area.bytes = 624 := rfl

example {base} (c : Call base) : specification.stepBound c = 6857801 := by
  change 25 + Crypto.Kzg.Domain.Qualified.ARM64.stepBound +
    (1 + (4096 * 64 + ((4096 * (factorCost + 5) + (7 + (Crypto.Kzg.BatchInverse.ARM64.bodyBound 4096 + 16)) +
      6 + 4096 * termCost) + 7 + (7 + powerCost) + finalCost)) + 16) = _
  decide +kernel

open Crypto.ARM64.Imported (InstructionObservation)
example {base} (c : Call base) (env : c.Environment) (es : List InstructionObservation) (out : Arm64.State)
    (run : specification.scheduled c env es out) :
    Crypto.ARM64.Linked.LinkedSchedule (imageAt base) env 0 c.cpu es out := run

example {base} (c : Call base) (out : Arm64.State) (h : specification.result c out) :
    out.readReg64 .x0 = 0#64 ∧
    reference (residue c.cpu.mem (request c.cpu).z) ((request c.cpu).inputs c.cpu.mem) =
      .ok (residue out.mem (request c.cpu).result) ∧
    out.pc = c.cpu.readReg64 .lr ∧ out.sp = c.cpu.sp :=
  ⟨h.status,reference_output c h,h.pc,h.stackRestored⟩

end Crypto.Kzg.Evaluate.ARM64

namespace Crypto.Kzg.Evaluate.X86_64

example : Crypto.Baseline.Stateless.Equal kzg_evaluate.requirements := kzg_evaluate.equal

example {base} (c : Caller base) : (layoutAt c.ctx.entry).area.bytes = 520 := rfl

example {base} (c : Caller base) : specification.stepBound c = 12077240 := by
  change 25 + Crypto.Kzg.Domain.Qualified.X86_64.stepBound c.ctx.profile +
    (2 + (4096 * 64 + ((4096 * (factorCost + 5) + (7 + (Crypto.Kzg.BatchInverse.X86_64.bodyBound 4096 + 16)) +
      11 + 4096 * termCost) + 7 + (7 + powerCost) + finalCost)) + 16) = _
  cases c.ctx.profile <;> decide +kernel

open X86 Crypto.X86_64 Crypto.X86_64.Linked
example {base} (c : Caller base) (env : c.Environment) (es : List Event) (out : Cpu)
    (run : specification.scheduled c env es out) :
    ∃ (m : Mem) (e : Entry c.ctx env m) (body tail : List Event) (t : Cpu),
      es = (preludeTrace c.ctx ++ body) ++ tail ∧ Visit e body t ∧
      Schedule c.ctx.adx c.ctx.base c.ctx.auth env ((preludeTrace c.ctx).length + body.length) t tail out := run

example {base} (c : Caller base) (out : Cpu) (h : specification.result c out) :
    out.regs.get .rax = 0#64 ∧
    reference (residue (view c.ctx.entry) c.ctx.req.z) (c.ctx.req.inputs (view c.ctx.entry)) =
      .ok (residue (view out) c.ctx.req.result) ∧
    out.rip = c.ctx.entry.mem.readSize .q (c.ctx.entry.regs.get .rsp) ∧
    out.regs.get .rsp = c.ctx.entry.regs.get .rsp + 8#64 ∧
    Crypto.Kzg.FrPow.X86_64.abiPlatform out = Crypto.Kzg.FrPow.X86_64.abiPlatform c.ctx.entry :=
  ⟨h.status,reference_output c h,h.pc,h.stack,h.platform⟩

end Crypto.Kzg.Evaluate.X86_64

namespace Crypto.Kzg.Evaluate.RISCV64

example : Crypto.Baseline.Stateless.Equal kzg_evaluate.requirements := kzg_evaluate.equal

example {base} (c : Caller base) : (layoutAt c.cpu).area.bytes = 800 := rfl

example {base} (c : Caller base) : specification.stepBound c = 15050490 := by
  change 25 + Crypto.Kzg.Domain.Qualified.RISCV64.stepBound +
    (1 + (4096 * 64 + ((4096 * (factorCost + 5) + (7 + (Crypto.Kzg.BatchInverse.RISCV64.bodyBound 4096 + 16)) +
      6 + 4096 * termCost) + 7 + (7 + powerCost) + finalCost)) + 16) = _
  decide +kernel

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort (Machine StateAgrees SystemRegistersAgree)
example {base} (c : Caller base) (env : c.Environment) (es : Events) (out : CPU)
    (run : specification.scheduled c env es out) :
    ∃ (m : Machine) (mem : Arm64.Memory) (e : Entry c env m mem) (n final : Machine)
      (t : CPU) (body tail : Events), es = (preludeTrace c.ctx ++ body) ++ tail ∧
      DomainSerial.Through e.call e.ambient body t n ∧
      SailRun c.cpu.pc env.schedule ((preludeTrace c.ctx).length + body.length) n t tail final out ∧
      StateAgrees final out ∧ SystemRegistersAgree c.machine final := run

example {base} (c : Caller base) (out : CPU) (h : specification.result c out) :
    out.reg 10#5 = 0#64 ∧
    reference (residue c.cpu.mem (request c.cpu).z) ((request c.cpu).inputs c.cpu.mem) =
      .ok (residue out.mem (request c.cpu).result) ∧
    out.pc = c.cpu.reg 1#5 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧
    out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5 :=
  ⟨h.status,reference_output c h,h.pc,h.stack,h.gp,h.tp⟩

end Crypto.Kzg.Evaluate.RISCV64
