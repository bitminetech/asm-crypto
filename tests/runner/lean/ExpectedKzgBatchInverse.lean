import Proofs.KzgBatchInverseEqual
import Proofs.KzgBatchInverse.ARMFPCR

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

open Crypto.Kzg.BatchInverse
open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.FrInverse (encodeValue decodeValue)

example (xs : List Nat) :
    reference xs = (Fr.batchInverse (xs.map decodeValue).toArray).toList.map encodeValue := rfl

namespace Crypto.Kzg.BatchInverse.ARM64

example : Crypto.Baseline.Stateless.Equal kzg_batch_inverse.requirements := kzg_batch_inverse.equal
example {base} (c : Call base) :
    (layoutAt c.cpu).area.bytes = 352 := rfl

example {base} (c : Call base) :
    specification.stepBound c = (request c.cpu).count * 741 + 117603 := by
  change 32 + ((request c.cpu).count * (downBound + upBound) + (6 + turnBound)) + 2 + 16 = _
  rw [show downBound + upBound = 741 by decide +kernel, show turnBound = 117547 by decide +kernel]
  omega

open Crypto.ARM64.Imported (InstructionObservation)
example {base} (c : Call base) (env : c.Environment) (es : List InstructionObservation) (out : Arm64.State)
    (run : specification.scheduled c env es out) :
    Crypto.ARM64.Linked.LinkedSchedule (imageAt base) env 0 c.cpu es out := run

example {base} (c : Call base) (out : Arm64.State) (h : specification.result c out) :
    out.readReg64 .x0 = 0#64 ∧
    (request c.cpu).outputs out.mem = reference ((request c.cpu).inputs c.cpu.mem) ∧
    out.pc = c.cpu.readReg64 .lr ∧ out.sp = c.cpu.sp :=
  ⟨h.status,h.output,h.pc,h.stackRestored⟩

end Crypto.Kzg.BatchInverse.ARM64

namespace Crypto.Kzg.BatchInverse.X86_64

example : Crypto.Baseline.Stateless.Equal kzg_batch_inverse.requirements := kzg_batch_inverse.equal
example {base} (c : Caller base) :
    (layoutAt c.ctx.entry).area.bytes = 328 := rfl

example {base} (c : Caller base) :
    specification.stepBound c = (request c.ctx.entry).count * 948 + 160455 := by
  change 32 + ((request c.ctx.entry).count * (downBound + upBound) + (6 + turnBound)) + 2 + 16 = _
  rw [show downBound + upBound = 948 by decide +kernel, show turnBound = 160399 by decide +kernel]
  omega

open X86 Crypto.X86_64 Crypto.X86_64.Linked
example {base} (c : Caller base) (env : c.Environment) (es : List Event) (out : Cpu)
    (run : specification.scheduled c env es out) :
    Schedule c.ctx.adx c.ctx.base c.ctx.auth env 0 c.ctx.entry es out ∧
    ∃ serial, c.ctx.Path c.ctx.entry es serial ∧ ∀ p, ¬c.ctx.scope.exclusive p →
      serial.mem.read p = c.ctx.entry.mem.read p := run

example {base} (c : Caller base) (out : Cpu) (h : specification.result c out) :
    out.regs.get .rax = 0#64 ∧
    (request c.ctx.entry).outputs (view out) = reference ((request c.ctx.entry).inputs (view c.ctx.entry)) ∧
    out.rip = c.ctx.entry.mem.readSize .q (c.ctx.entry.regs.get .rsp) ∧
    out.regs.get .rsp = c.ctx.entry.regs.get .rsp + 8#64 ∧
    Crypto.Kzg.FrPow.X86_64.abiPlatform out = Crypto.Kzg.FrPow.X86_64.abiPlatform c.ctx.entry :=
  ⟨h.status,h.output,h.pc,h.stack,h.platform⟩

end Crypto.Kzg.BatchInverse.X86_64

namespace Crypto.Kzg.BatchInverse.RISCV64

example : Crypto.Baseline.Stateless.Equal kzg_batch_inverse.requirements := kzg_batch_inverse.equal
example {base} (c : Call base) :
    (layoutAt c.cpu).area.bytes = 464 := rfl

example {base} (c : Call base) :
    specification.stepBound c = (request c.cpu).count * 1305 + 222920 := by
  change 32 + ((request c.cpu).count * (downBound + upBound) + (6 + turnBound)) + 2 + 16 = _
  rw [show downBound + upBound = 1305 by decide +kernel, show turnBound = 222864 by decide +kernel]
  omega

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort (StateAgrees SystemRegistersAgree)
example {base} (c : Call base) (env : c.Environment) (es : Events) (out : CPU)
    (run : specification.scheduled c env es out) :
    ∃ n, SailRun env.schedule 0 c.machine c.cpu es n out ∧
      StateAgrees n out ∧ SystemRegistersAgree c.machine n := run

example {base} (c : Call base) (out : CPU) (h : specification.result c out) :
    out.reg 10#5 = 0#64 ∧
    (request c.cpu).outputs out.mem = reference ((request c.cpu).inputs c.cpu.mem) ∧
    out.pc = c.cpu.reg 1#5 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧
    out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5 :=
  ⟨h.status,h.output,h.pc,h.stack,h.gp,h.tp⟩

end Crypto.Kzg.BatchInverse.RISCV64
