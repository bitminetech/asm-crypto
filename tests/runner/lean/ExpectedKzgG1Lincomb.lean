import Proofs.KzgG1LincombEqual
import Proofs.KzgG1Lincomb.ARMFPCR

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

open Crypto.Kzg.G1Lincomb
open EthLib.Cryptography.Kzg (g1LincombPoints)
open EthLib.Cryptography.Bls (Fr G1)
open Crypto.Kzg.G1Fft (HasPoint)

example (size : Nat) (points : Array Point) (scalars : Array Fr) :
    reference size points scalars =
      (if size < 8 + 32*points.size + 258*144 then (1,none) else
        match g1LincombPoints points scalars with
        | .ok p => (0,some p)
        | .error _ => (2,none) : BitVec 64 × Option Point) := rfl

example {r : Request} {m t : Arm64.Memory} {code : BitVec 64} (h : r.Result m t code) :
    (r.size < required r.n → code = 1) ∧
    (required r.n ≤ r.size → code = 0 ∧ ∃ p,
      g1LincombPoints (r.src m).toArray (r.xs m).toArray = .ok p ∧ HasPoint t r.out p) := by
  refine ⟨h.2.2.2,fun room => ⟨h.2.2.1 room,?_⟩⟩
  obtain ⟨p,eq,pt⟩ := h.2.1 (h.2.2.1 room)
  refine ⟨p,?_,pt⟩
  unfold reference at eq
  rw [Vector.size_toArray,if_neg (Nat.not_lt.mpr room)] at eq
  split at eq <;> simp_all only [Option.some.injEq,reduceCtorEq]

namespace Crypto.Kzg.G1Lincomb.ARM64

example : Crypto.Baseline.Stateless.Equal kzg_g1_lincomb.requirements := kzg_g1_lincomb.equal
example {base} (c : Call base) :
    (layoutAt c.cpu).area.bytes = 1520 := rfl

example {base} (c : Call base) :
    specification.stepBound c =
      (let n := c.n; (1 + 33*n + 32*(n+776)) * (12471 + 256) + 1 + 48) := by
  change instructionBound c.n = _
  unfold instructionBound innerBound
  rw [show Session.price = 12471 by decide +kernel]
  rfl

open Crypto.ARM64.Imported (InstructionObservation)
example {base} (c : Call base) (env : c.Environment) (es : List InstructionObservation) (out : Arm64.State)
    (run : specification.scheduled c env es out) :
    Crypto.ARM64.Linked.LinkedSchedule (programs base) env 0 c.cpu es out := run

example {base} (c : Call base) (out : Arm64.State) (h : specification.result c out) :
    (request c.cpu c.n c.size).Result c.cpu.mem out.mem (out.readReg64 .x0) ∧
    (out.readReg64 .x0 ≠ 0 → ∀ p, (request c.cpu c.n c.size).writable p → out.mem.cells p = c.cpu.mem.cells p) ∧
    out.pc = c.cpu.readReg64 .lr ∧ out.sp = c.cpu.sp :=
  ⟨h.output,h.rollback,h.pc,h.stackRestored⟩

end Crypto.Kzg.G1Lincomb.ARM64

namespace Crypto.Kzg.G1Lincomb.X86_64

example : Crypto.Baseline.Stateless.Equal kzg_g1_lincomb.requirements := kzg_g1_lincomb.equal
example {base} (c : Caller base) :
    (layoutAt c.ctx.entry).area.bytes + 8 = 1488 := rfl

example {base} (c : Caller base) :
    specification.stepBound c =
      (let n := c.ctx.n; (1 + 33*n + 32*(n+776)) * (27786 + 256) + 1 + 48) := by
  change instructionBound c.ctx.n = _
  unfold instructionBound innerBound
  rw [show Session.price = 27786 by decide +kernel]
  rfl

open X86 Crypto.X86_64 Crypto.X86_64.Linked
example {base} (c : Caller base) (env : c.Environment) (es : List Event) (out : Cpu)
    (run : specification.scheduled c env es out) :
    Schedule c.ctx.adx c.ctx.base c.ctx.auth env 0 c.ctx.entry es out ∧
    ∃ serial, LocalPath c.ctx c.ctx.entry es serial ∧ ∀ p, ¬(scopeAt c.ctx c.rom).exclusive p →
      serial.mem.read p = c.ctx.entry.mem.read p := run

example {base} (c : Caller base) (out : Cpu) (h : specification.result c out) :
    c.ctx.req.Result (view c.ctx.entry) (view out) (out.regs.get .rax) ∧
    (out.regs.get .rax ≠ 0 → ∀ p, c.ctx.req.writable p → (view out).cells p = (view c.ctx.entry).cells p) ∧
    out.rip = c.ctx.entry.mem.readSize .q (c.ctx.entry.regs.get .rsp) ∧
    out.regs.get .rsp = c.ctx.entry.regs.get .rsp + 8#64 ∧
    Crypto.Kzg.FrPow.X86_64.abiPlatform out = Crypto.Kzg.FrPow.X86_64.abiPlatform c.ctx.entry :=
  ⟨h.output,h.rollback,h.pc,h.stack,h.platform⟩

end Crypto.Kzg.G1Lincomb.X86_64

namespace Crypto.Kzg.G1Lincomb.RISCV64

example : Crypto.Baseline.Stateless.Equal kzg_g1_lincomb.requirements := kzg_g1_lincomb.equal
example {base} (c : Call base) :
    (layoutAt c.cpu).area.bytes = 1616 := rfl

example {base} (c : Call base) :
    specification.stepBound c =
      (let n := c.n; (1 + 33*n + 32*(n+776)) * (23803 + 256) + 1 + 48) := by
  change instructionBound c.n = _
  unfold instructionBound innerBound
  rw [show Session.price = 23803 by decide +kernel]
  rfl

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort (StateAgrees SystemRegistersAgree)
example {base} (c : Call base) (env : c.Environment) (es : Events) (out : CPU)
    (run : specification.scheduled c env es out) :
    ∃ n, SailRun c.cpu env.schedule 0 c.machine c.cpu es n out ∧
      Crypto.BlsClearCofactor.RISCV64.Retirement env.schedule 0 c.machine c.cpu es n out ∧
      StateAgrees n out ∧ SystemRegistersAgree c.machine n := run

example {base} (c : Call base) (out : CPU) (h : specification.result c out) :
    (request c.cpu c.n c.size).Result c.cpu.mem out.mem (out.reg 10#5) ∧
    (out.reg 10#5 ≠ 0 → ∀ p, (request c.cpu c.n c.size).writable p → out.mem.cells p = c.cpu.mem.cells p) ∧
    out.pc = c.cpu.reg 1#5 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧
    out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5 :=
  ⟨h.output,h.rollback,h.pc,h.stack,h.gp,h.tp⟩

end Crypto.Kzg.G1Lincomb.RISCV64
