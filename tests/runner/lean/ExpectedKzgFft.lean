import Proofs.KzgFftEqual
import Proofs.KzgFft.ARMFPCR

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

open Crypto.Kzg.Fft
open EthLib.Cryptography.Kzg (fftField)
open Crypto.Kzg.FrInverse (encodeValue decodeValue)
open Crypto.Kzg.BatchInverse (words)

example (values roots : List Nat) (inverse : Bool) :
    reference values roots inverse =
      (fftField (values.map decodeValue).toArray (roots.map decodeValue).toArray inverse).toList.map encodeValue := rfl

namespace Crypto.Kzg.Fft.ARM64

example : Crypto.Baseline.Stateless.Equal kzg_fft.requirements := kzg_fft.equal
example {base} (c : Call base) :
    (layoutAt c.cpu).area.bytes = 160 := rfl

example {base} (c : Call base) :
    specification.stepBound c =
      (let k := c.k; 25 + (8 + 2^k * 24) + 8 + (k * (2^k/2 + 2) + 1 + (1 + 2^k)) * (6 * 367) + 16) := by
  unfold specification
  change 25 + (8 + 2^c.k * 24) + 8 + (c.k * (2^c.k/2 + 2) + 1 + (1 + 2^c.k)) * (6 * Joint.limit) + 16 = _
  rw [show Joint.limit = 367 by decide +kernel]

open Crypto.ARM64.Imported (InstructionObservation)
example {base} (c : Call base) (env : c.Environment) (es : List InstructionObservation) (out : Arm64.State)
    (run : specification.scheduled c env es out) :
    Crypto.ARM64.Linked.LinkedSchedule (imageAt base) env 0 c.cpu es out := run

example {base} (c : Call base) (out : Arm64.State) (h : specification.result c out) :
    out.readReg64 .x0 = 0#64 ∧
    (let r := request c.cpu c.k c.inverse
     words r.state out.mem 0 r.n = reference (words r.state c.cpu.mem 0 r.n)
       (words r.roots c.cpu.mem 0 r.n) r.inverse) ∧
    out.pc = c.cpu.readReg64 .lr ∧ out.sp = c.cpu.sp :=
  ⟨h.status,h.output,h.pc,h.stackRestored⟩

end Crypto.Kzg.Fft.ARM64

namespace Crypto.Kzg.Fft.X86_64

example : Crypto.Baseline.Stateless.Equal kzg_fft.requirements := kzg_fft.equal
example {base} (c : Caller base) :
    (layoutAt c.ctx.entry).area.bytes = 208 := rfl

example {base} (c : Caller base) :
    specification.stepBound c =
      (let k := c.ctx.k; 25 + (25 + 2^k * (17 + 8*k + 32)) + 8 + (k * (2^k/2 + 2) + 1 + (1 + 2^k)) * (6 * 440) + 16) := by
  unfold specification
  change 25 + (25 + 2^c.ctx.k * (17 + 8*c.ctx.k + 32)) + 8 + (c.ctx.k * (2^c.ctx.k/2 + 2) + 1 + (1 + 2^c.ctx.k)) * (6 * Joint.limit) + 16 = _
  rw [show Joint.limit = 440 by decide +kernel]

open X86 Crypto.X86_64 Crypto.X86_64.Linked
example {base} (c : Caller base) (env : c.Environment) (es : List Event) (out : Cpu)
    (run : specification.scheduled c env es out) :
    Schedule c.ctx.adx c.ctx.base c.ctx.auth env 0 c.ctx.entry es out ∧
    ∃ serial, c.ctx.Path c.ctx.entry es serial ∧ ∀ p, ¬c.ctx.scope.exclusive p →
      serial.mem.read p = c.ctx.entry.mem.read p := run

example {base} (c : Caller base) (out : Cpu) (h : specification.result c out) :
    out.regs.get .rax = 0#64 ∧
    (let r := c.ctx.req
     words r.state (view out) 0 r.n = reference (words r.state (view c.ctx.entry) 0 r.n)
       (words r.roots (view c.ctx.entry) 0 r.n) r.inverse) ∧
    out.rip = c.ctx.entry.mem.readSize .q (c.ctx.entry.regs.get .rsp) ∧
    out.regs.get .rsp = c.ctx.entry.regs.get .rsp + 8#64 ∧
    Crypto.Kzg.FrPow.X86_64.abiPlatform out = Crypto.Kzg.FrPow.X86_64.abiPlatform c.ctx.entry :=
  ⟨h.status,h.output,h.pc,h.stack,h.platform⟩

end Crypto.Kzg.Fft.X86_64

namespace Crypto.Kzg.Fft.RISCV64

example : Crypto.Baseline.Stateless.Equal kzg_fft.requirements := kzg_fft.equal
example {base} (c : Call base) :
    (layoutAt c.cpu).area.bytes = 256 := rfl

example {base} (c : Call base) :
    specification.stepBound c =
      (let k := c.k; 25 + (2 + (9 + k*4 + 2^k * (12 + 7*k + 32))) + 8 + (k * (2^k/2 + 2) + 1 + (1 + 2^k)) * (6 * 661) + 16) := by
  unfold specification
  change 25 + (2 + (9 + c.k*4 + 2^c.k * (12 + 7*c.k + 32))) + 8 + (c.k * (2^c.k/2 + 2) + 1 + (1 + 2^c.k)) * (6 * Joint.limit) + 16 = _
  rw [show Joint.limit = 661 by decide +kernel]

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort (StateAgrees SystemRegistersAgree)
example {base} (c : Call base) (env : c.Environment) (es : Events) (out : CPU)
    (run : specification.scheduled c env es out) :
    ∃ n, SailRun c.cpu.pc env.schedule 0 c.machine c.cpu es n out ∧
      Crypto.BlsClearCofactor.RISCV64.Retirement env.schedule 0 c.machine c.cpu es n out ∧
      StateAgrees n out ∧ SystemRegistersAgree c.machine n := run

example {base} (c : Call base) (out : CPU) (h : specification.result c out) :
    out.reg 10#5 = 0#64 ∧
    (let r := request c.cpu c.k c.inverse
     words r.state out.mem 0 r.n = reference (words r.state c.cpu.mem 0 r.n)
       (words r.roots c.cpu.mem 0 r.n) r.inverse) ∧
    out.pc = c.cpu.reg 1#5 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧
    out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5 :=
  ⟨h.status,h.output,h.pc,h.stack,h.gp,h.tp⟩

end Crypto.Kzg.Fft.RISCV64
