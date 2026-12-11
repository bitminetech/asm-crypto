import Proofs.X25519SubStandardEqual

open Crypto.Baseline
open Crypto.X25519.Sub.Standard
open EthLib.Base.ByteOrder (ofLE)
open Crypto.Reference.Curve25519Sub (FieldElement modulus differenceReference)

example (a b out : FieldElement) (r : FieldResult a b out) :
    ofLE out = representative a b ∧ out = reference a b ∧ ofLE out < 2 ^ 256 ∧
    (fieldValue out : EthLib.Cryptography.X25519.Fp) = fieldValue a - fieldValue b ∧
    ofLE out % modulus = differenceReference a b := by
  refine ⟨r.exactRepresentative, r.bytes, r.representativeBound, r.field, ?_⟩
  rw [r.exactRepresentative, representative]
  exact (Crypto.Reference.Curve25519Sub.foldedDifference_reference a b).2

example : statusReference = 0 := rfl

namespace Crypto.X25519.Sub.Standard.ARM64

open Crypto.Ed25519.Sub.ARM64.Standard (leftAddr rightAddr resultAddr subScope)

example : Stateless.Equal x25519_sub.requirements := x25519_sub.equal

example {base} (c : Invocation base) :
    leftAddr c.cpu = c.cpu.readReg64 .x0 ∧ rightAddr c.cpu = c.cpu.readReg64 .x1 ∧
    resultAddr c.cpu = c.cpu.readReg64 .x2 ∧ specification.stepBound c = 21 :=
  ⟨rfl, rfl, rfl, rfl⟩

example {base} (c : Invocation base) (out : Arm64.State) (r : specification.result c out) :
    out.readReg64 .x0 = 0 ∧ out.pc = c.cpu.readReg64 .lr ∧ out.status = .Running ∧
    Crypto.ARM64.Imported.ModeledCPUABI c.cpu out ∧
    (∀ p, (subScope base c.cpu).protected p → out.mem.perm p = c.cpu.mem.perm p) :=
  ⟨r.native.status, r.native.returns, r.native.live, r.native.abi, r.permissions⟩

example {base} (c : Invocation base) env trace out weight cost
    (run : specification.costed c env weight trace out cost) :
    Crypto.Poly1305.ARM64.ScheduledExecution
      (Crypto.Ed25519.Sub.ARM64.image base) env 0 c.cpu trace out ∧
    cost = traceCost weight trace := run

example {base} (c : Invocation base) (out : Arm64.State) (r : specification.result c out) :
    ∀ p, (subScope base c.cpu).protected p →
      ¬ (Crypto.X25519.Add.fieldRegion (resultAddr c.cpu)).Contains p →
      out.mem.cells p = c.cpu.mem.cells p := r.native.outside

end Crypto.X25519.Sub.Standard.ARM64

namespace Crypto.X25519.Sub.Standard.X86_64

open X86
open Crypto.Ed25519.Sub.X86_64 (leftAddr rightAddr resultAddr)
open Crypto.Ed25519.Sub.X86_64.Standard (callScope stackRegion)

example : Stateless.Equal x25519_sub.requirements := x25519_sub.equal

example {base} (c : Invocation base) :
    leftAddr c.cpu = c.cpu.regs.get .rdi ∧ rightAddr c.cpu = c.cpu.regs.get .rsi ∧
    resultAddr c.cpu = c.cpu.regs.get .rdx ∧ (stackRegion c.cpu).bytes = 8 ∧
    specification.stepBound c = 23 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

example {base} (c : Invocation base) (out : Cpu) (r : specification.result c out) :
    out.regs.get .rax = 0 ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8 ∧ out.ms = none ∧
    (∀ i : Fin 6, out.regs.get (Crypto.X86_64.savedReg i) =
      c.cpu.regs.get (Crypto.X86_64.savedReg i)) ∧
    Crypto.X86_64.platformState out = Crypto.X86_64.platformState c.cpu :=
  ⟨r.native.status, r.native.returns, r.native.stack, r.native.live, r.native.regs, r.native.platform⟩

example {base} (c : Invocation base) env trace out weight cost
    (run : specification.costed c env weight trace out cost) :
    Crypto.X25519.Add.X86_64.ScheduledExecution Crypto.Ed25519.Sub.X86_64.instructions
      base c.authority env 0 c.cpu trace out ∧
    cost = (trace.map weight).sum := run

example {base} (c : Invocation base) (out : Cpu) (r : specification.result c out) :
    ∀ p, (callScope base c.cpu).protected p →
      ¬ (Crypto.X25519.Add.fieldRegion (resultAddr c.cpu)).Contains p →
      out.mem.read p = c.cpu.mem.read p := r.native.unchanged

end Crypto.X25519.Sub.Standard.X86_64

namespace Crypto.X25519.Sub.Standard.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort (Machine StateAgrees SystemRegistersAgree OpSchedule polyInstruction)
open Crypto.Poly1305.RISCV64 (Op ScheduledExecution)
open Crypto.Ed25519.Sub.RISCV64.Standard (leftAddr rightAddr resultAddr callScope SailEnvironment)

example : Stateless.Equal x25519_sub.requirements := x25519_sub.equal

example {base} (c : Invocation base) :
    leftAddr c.cpu = c.cpu.reg 10#5 ∧ rightAddr c.cpu = c.cpu.reg 11#5 ∧
    resultAddr c.cpu = c.cpu.reg 12#5 ∧ specification.stepBound c = 55 :=
  ⟨rfl, rfl, rfl, rfl⟩

example {base} (c : Invocation base) (env : SailEnvironment c) trace (out : CPU × Machine)
    (run : specification.scheduled c env trace out) :
    OpSchedule polyInstruction Op.width Op.step Op.accesses env.legacy.schedule 0 env.machine
      c.cpu trace out.2 out.1 ∧ StateAgrees out.2 out.1 ∧ SystemRegistersAgree env.machine out.2 := run.2

example {base} (c : Invocation base) (out : CPU × Machine) (r : specification.result c out) :
    out.1.reg 10#5 = 0 ∧ out.1.pc = c.cpu.reg 1#5 ∧ out.1.reg 2#5 = c.cpu.reg 2#5 ∧
    out.1.reg 3#5 = c.cpu.reg 3#5 ∧ out.1.reg 4#5 = c.cpu.reg 4#5 ∧
    (∀ p, (callScope base c.cpu).protected p → out.1.mem.perm p = c.cpu.mem.perm p) :=
  ⟨r.native.status, r.native.returnPc, r.native.saved _ (by decide),
    r.native.saved _ (by decide), r.native.saved _ (by decide), r.permissions⟩

example {base} (c : Invocation base) (out : CPU × Machine) (r : specification.result c out) :
    ∀ p, (callScope base c.cpu).protected p →
      ¬ (Crypto.X25519.Add.fieldRegion (resultAddr c.cpu)).Contains p →
      out.1.mem.cells p = c.cpu.mem.cells p := r.native.outside

end Crypto.X25519.Sub.Standard.RISCV64
