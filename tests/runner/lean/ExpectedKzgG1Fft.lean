import Proofs.KzgG1FftEqual
import Proofs.KzgG1Fft.ARMFPCR

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

open Crypto.Kzg.G1Fft
open EthLib.Cryptography.Kzg (fftG1)
open EthLib.Cryptography.Bls (Fr G1)

example (values : Array Point) (roots : Array Fr) :
    reference values roots = fftG1 values roots := rfl

example {r : Request} {m t : Arm64.Memory} (h : r.Result m t) :
    let result := fftG1 (asVector r.k (cells r.state m)).toArray (asVector r.k (factors r.roots m)).toArray
    Canonical r.state t r.n ∧ result.size = r.n ∧
      ∀ i : Fin r.n, Crypto.BlsG1Double.onCurve (cells r.state t i.val) ∧
        ∃ p, result[i.val]? = some p ∧ G1.projectiveEq (cells r.state t i.val) p = true := h

namespace Crypto.Kzg.G1Fft.ARM64

example : Crypto.Baseline.Stateless.Equal kzg_g1_fft.requirements := kzg_g1_fft.equal
example {base} (c : Call base) :
    (layoutAt c.cpu).area.bytes = 2368 := rfl

example {base} (c : Call base) :
    specification.stepBound c =
      (let k := c.k; (8 + 2^k * 66) + (k * (2^k/2 + 2) + 1) * (8 * 4173486) + 44) := by
  change instructionBound c.k = _
  unfold instructionBound
  rw [show Session.price = 4173486 by decide +kernel]
  rfl

open Crypto.ARM64.Imported (InstructionObservation)
example {base} (c : Call base) (env : c.Environment) (es : List InstructionObservation) (out : Arm64.State)
    (run : specification.scheduled c env es out) :
    Crypto.ARM64.Linked.LinkedSchedule (programs base) env 0 c.cpu es out := run

example {base} (c : Call base) (out : Arm64.State) (h : specification.result c out) :
    out.readReg64 .x0 = 0#64 ∧
    (request c.cpu c.k).Result c.cpu.mem out.mem ∧
    out.pc = c.cpu.readReg64 .lr ∧ out.sp = c.cpu.sp :=
  ⟨h.status,h.output,h.pc,h.stackRestored⟩

end Crypto.Kzg.G1Fft.ARM64

namespace Crypto.Kzg.G1Fft.X86_64

example : Crypto.Baseline.Stateless.Equal kzg_g1_fft.requirements := kzg_g1_fft.equal
example {base} (c : Caller base) :
    (layoutAt c.ctx.entry).area.bytes + 8 = 2288 := rfl

example {base} (c : Caller base) :
    specification.stepBound c =
      (let k := c.ctx.k; (25 + 2^k * (17 + 8*k + 144)) + (k * (2^k/2 + 2) + 1) * (8 * 9403672) + 44) := by
  change instructionBound c.ctx.k = _
  unfold instructionBound
  rw [show Session.price = 9403672 by decide +kernel]
  rfl

open X86 Crypto.X86_64 Crypto.X86_64.Linked
example {base} (c : Caller base) (env : c.Environment) (es : List Event) (out : Cpu)
    (run : specification.scheduled c env es out) :
    Schedule c.ctx.adx c.ctx.base c.ctx.auth env 0 c.ctx.entry es out ∧
    ∃ serial, LocalPath c.ctx c.ctx.entry es serial ∧ ∀ p, ¬(scopeAt c.ctx c.rom).exclusive p →
      serial.mem.read p = c.ctx.entry.mem.read p := run

example {base} (c : Caller base) (out : Cpu) (h : specification.result c out) :
    out.regs.get .rax = 0#64 ∧
    c.ctx.req.Result (view c.ctx.entry) (view out) ∧
    out.rip = c.ctx.entry.mem.readSize .q (c.ctx.entry.regs.get .rsp) ∧
    out.regs.get .rsp = c.ctx.entry.regs.get .rsp + 8#64 ∧
    Crypto.Kzg.FrPow.X86_64.abiPlatform out = Crypto.Kzg.FrPow.X86_64.abiPlatform c.ctx.entry :=
  ⟨h.status,h.output,h.pc,h.stack,h.platform⟩

end Crypto.Kzg.G1Fft.X86_64

namespace Crypto.Kzg.G1Fft.RISCV64

example : Crypto.Baseline.Stateless.Equal kzg_g1_fft.requirements := kzg_g1_fft.equal
example {base} (c : Call base) :
    (layoutAt c.cpu).area.bytes = 2480 := rfl

example {base} (c : Call base) :
    specification.stepBound c =
      (let k := c.k; (2 + (9 + k*4 + 2^k * (12 + 7*k + 144))) + (k * (2^k/2 + 2) + 1) * (8 * 8075357) + 44) := by
  change instructionBound c.k = _
  unfold instructionBound
  rw [show Session.price = 8075357 by decide +kernel]
  rfl

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort (StateAgrees SystemRegistersAgree)
example {base} (c : Call base) (env : c.Environment) (es : Events) (out : CPU)
    (run : specification.scheduled c env es out) :
    ∃ n, SailRun c.cpu env.schedule 0 c.machine c.cpu es n out ∧
      Crypto.BlsClearCofactor.RISCV64.Retirement env.schedule 0 c.machine c.cpu es n out ∧
      StateAgrees n out ∧ SystemRegistersAgree c.machine n := run

example {base} (c : Call base) (out : CPU) (h : specification.result c out) :
    out.reg 10#5 = 0#64 ∧
    (request c.cpu c.k).Result c.cpu.mem out.mem ∧
    out.pc = c.cpu.reg 1#5 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧
    out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5 :=
  ⟨h.status,h.output,h.pc,h.stack,h.gp,h.tp⟩

end Crypto.Kzg.G1Fft.RISCV64
