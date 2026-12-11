import Proofs.X25519MulA24

open Crypto.Baseline
open Crypto.X25519.MulA24
open Crypto.X25519.Add (FieldElement fieldRegion)
open EthLib.Base.ByteOrder (ofLE)

example (a out : FieldElement) (r : FieldResult a out) :
    ofLE out = representative a ∧ out = reference a ∧ ofLE out < 2 ^ 256 ∧
    (fieldValue out : EthLib.Cryptography.X25519.Fp) = a24 * fieldValue a :=
  ⟨r.exactRepresentative, r.bytes, r.representativeBound, r.field⟩

namespace Crypto.X25519.MulA24.ARM64

example : Stateless.Equal x25519_mul_a24.requirements := x25519_mul_a24.equal

example {base} (c : Invocation base) :
    leftAddr c.cpu = c.cpu.readReg64 .x0 ∧ resultAddr c.cpu = c.cpu.readReg64 .x1 ∧
    specification.stepBound c = 30 := ⟨rfl, rfl, rfl⟩

example {base} (c : Invocation base) (out : Arm64.State) (r : specification.result c out) :
    out.readReg64 .x0 = 0 ∧ out.pc = c.cpu.readReg64 .lr ∧ out.status = .Running ∧
    Crypto.ARM64.Imported.ModeledCPUABI c.cpu out ∧
    (∀ p, (mulScope base c.cpu).protected p → out.mem.perm p = c.cpu.mem.perm p) ∧
    (∀ p, (mulScope base c.cpu).protected p → ¬(fieldRegion (resultAddr c.cpu)).Contains p →
      out.mem.cells p = c.cpu.mem.cells p) :=
  ⟨r.status, r.returns, r.live, r.abi, r.permissions, r.outside⟩

example {base} (c : Invocation base) env trace out weight cost
    (run : specification.costed c env weight trace out cost) :
    Crypto.Poly1305.ARM64.ScheduledExecution (image base) env 0 c.cpu trace out ∧
    cost = (trace.map weight).sum := run

end Crypto.X25519.MulA24.ARM64

namespace Crypto.X25519.MulA24.X86_64

open X86

example : Stateless.Equal x25519_mul_a24.requirements := x25519_mul_a24.equal

example {base} (c : Invocation base) :
    leftAddr c.cpu = c.cpu.regs.get .rdi ∧ resultAddr c.cpu = c.cpu.regs.get .rsi ∧
    (stackRegion c.cpu).bytes = 8 ∧ specification.stepBound c = 33 :=
  ⟨rfl, rfl, rfl, rfl⟩

example {base} (c : Invocation base) (out : Cpu) (r : specification.result c out) :
    out.regs.get .rax = 0 ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8 ∧ out.ms = none ∧
    (∀ i : Fin 6, out.regs.get (Crypto.X86_64.savedReg i) = c.cpu.regs.get (Crypto.X86_64.savedReg i)) ∧
    Crypto.X86_64.platformState out = Crypto.X86_64.platformState c.cpu ∧
    (∀ p, (callScope base c.cpu).protected p → ¬(fieldRegion (resultAddr c.cpu)).Contains p →
      out.mem.read p = c.cpu.mem.read p) :=
  ⟨r.status, r.returns, r.stack, r.live, r.regs, r.platform, r.unchanged⟩

example {base} (c : Invocation base) env trace out weight cost
    (run : specification.costed c env weight trace out cost) :
    Crypto.Poly1305.X86_64.ScheduledExecution instructions base c.authority env 0 c.cpu trace out ∧
    cost = (trace.map weight).sum := run

end Crypto.X25519.MulA24.X86_64

namespace Crypto.X25519.MulA24.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort (Machine StateAgrees SystemRegistersAgree OpSchedule polyInstruction)
open Crypto.Poly1305.RISCV64 (Op)

example : Stateless.Equal x25519_mul_a24.requirements := x25519_mul_a24.equal

example {base} (c : Invocation base) :
    leftAddr c.cpu = c.cpu.reg 10#5 ∧ resultAddr c.cpu = c.cpu.reg 11#5 ∧
    sailTransfer.specification.stepBound c = 41 := ⟨rfl, rfl, rfl⟩

example {base} (c : Invocation base) (env : SailEnvironment c) trace (out : CPU × Machine) weight cost
    (run : sailTransfer.specification.costed c env weight trace out cost) :
    OpSchedule polyInstruction Op.width Op.step Op.accesses env.legacy.schedule 0 env.machine
      c.cpu trace out.2 out.1 ∧ StateAgrees out.2 out.1 ∧ SystemRegistersAgree env.machine out.2 ∧
    cost = (trace.map weight).sum := ⟨run.2.1, run.2.2.1, run.2.2.2, run.1.2⟩

example {base} (c : Invocation base) (out : CPU × Machine) (r : sailTransfer.specification.result c out) :
    out.1.reg 10#5 = 0 ∧ out.1.pc = c.cpu.reg 1#5 ∧ out.1.reg 2#5 = c.cpu.reg 2#5 ∧
    out.1.reg 3#5 = c.cpu.reg 3#5 ∧ out.1.reg 4#5 = c.cpu.reg 4#5 ∧
    (∀ p, (callScope base c.cpu).protected p → out.1.mem.perm p = c.cpu.mem.perm p) ∧
    (∀ p, (callScope base c.cpu).protected p → ¬(fieldRegion (resultAddr c.cpu)).Contains p →
      out.1.mem.cells p = c.cpu.mem.cells p) :=
  ⟨r.status, r.returnPc, r.saved _ (by decide), r.saved _ (by decide), r.saved _ (by decide),
    r.permissions, r.outside⟩

end Crypto.X25519.MulA24.RISCV64
