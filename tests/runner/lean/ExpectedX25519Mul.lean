import Proofs.X25519MulStandard

open Crypto.Baseline
open Crypto.X25519.Add (FieldElement fieldRegion)

namespace Crypto.X25519.Mul.Standard

example (a b out : FieldElement) :
    RepresentsProduct a b out ↔ fieldValue out = reference a b :=
  representsProduct_iff_fieldValue a b out

namespace ARM64

example : BorrowedState.Equal x25519_mul.requirements := x25519_mul.equal

example {base} (c : Invocation base) :
    leftAddr c.cpu = c.cpu.readReg64 .x0 ∧ rightAddr c.cpu = c.cpu.readReg64 .x1 ∧
    resultAddr c.cpu = c.cpu.readReg64 .x2 ∧ (scratchRegion c.cpu).bytes = 64 ∧
    specification.stepBound c = 148 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

example {base} (c : Invocation base) :
    (fieldRegion (resultAddr c.cpu)).Disjoint (fieldRegion (leftAddr c.cpu)) ∧
    (fieldRegion (resultAddr c.cpu)).Disjoint (fieldRegion (rightAddr c.cpu)) :=
  ⟨c.resultLeftDisjoint, c.resultRightDisjoint⟩

example {base} (c : Invocation base) (out : FullState) (r : specification.result c out) :
    out.cpu.readReg64 .x0 = 0 ∧ out.cpu.pc = c.cpu.readReg64 .lr ∧ out.cpu.status = .Running ∧
    Crypto.ARM64.Imported.ModeledCPUABI c.cpu out.cpu ∧ out.fpcr = c.fpcr ∧
    (∀ p, (mulScope base c.cpu).protected p → out.cpu.mem.perm p = c.cpu.mem.perm p) ∧
    (∀ p, (mulScope base c.cpu).protected p → ¬(fieldRegion (resultAddr c.cpu)).Contains p →
      ¬(scratchRegion c.cpu).Contains p → out.cpu.mem.cells p = c.cpu.mem.cells p) ∧
    fieldValue (Crypto.X25519.Add.ARM64.readWords out.cpu.mem (resultAddr c.cpu)).bytes =
      reference (inputLeft c.cpu).bytes (inputRight c.cpu).bytes :=
  ⟨r.1.success, r.1.returns, r.1.live, r.1.abi, r.2, r.1.permissions, r.1.outside, r.1.fieldValue⟩

example {base} (c : Invocation base) env events out profile cost
    (run : specification.costed c env profile events out cost) :
    FramedExecution (image base) env 0 ⟨c.cpu, c.fpcr⟩ events out ∧
    cost = profile.traceCost events := run

end ARM64

namespace X86_64

open X86

example : BorrowedState.Equal x25519_mul.requirements := x25519_mul.equal

example {base} (c : Invocation base) :
    leftAddr c.cpu = c.cpu.regs.get .rdi ∧ rightAddr c.cpu = c.cpu.regs.get .rsi ∧
    resultAddr c.cpu = c.cpu.regs.get .rdx ∧ (scratchRegion c.cpu).bytes = 72 ∧
    (stackRegion c.cpu).bytes = 8 ∧ specification.stepBound c = 154 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

example {base} (c : Invocation base) :
    (fieldRegion (resultAddr c.cpu)).Disjoint (fieldRegion (leftAddr c.cpu)) ∧
    (fieldRegion (resultAddr c.cpu)).Disjoint (fieldRegion (rightAddr c.cpu)) :=
  ⟨c.separatesLeft, c.separatesRight⟩

example {base} (c : Invocation base) (out : Cpu) (r : specification.result c out) :
    out.regs.get .rax = 0 ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8 ∧ out.ms = none ∧
    (∀ i : Fin 6, out.regs.get (Crypto.X86_64.savedReg i) = c.cpu.regs.get (Crypto.X86_64.savedReg i)) ∧
    Crypto.X86_64.platformState out = Crypto.X86_64.platformState c.cpu ∧
    (∀ p, (callScope base c.cpu).protected p → ¬(fieldRegion (resultAddr c.cpu)).Contains p →
      ¬(scratchRegion c.cpu).Contains p → out.mem.read p = c.cpu.mem.read p) ∧
    fieldValue (Crypto.X25519.Add.X86_64.memoryWords out (resultAddr c.cpu)).bytes =
      reference (inputB c.cpu).bytes (inputA c.cpu).bytes :=
  ⟨r.success, r.returns, r.stack, r.live, r.regs, r.platform, r.unchanged, r.fieldValue⟩

example {base} (c : Invocation base) env trace out weight cost
    (run : specification.costed c env weight trace out cost) :
    Crypto.Poly1305.X86_64.ScheduledExecution instructions base c.authority env 0 c.cpu trace out ∧
    cost = (trace.map weight).sum := run

end X86_64

namespace RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort (Machine StateAgrees SystemRegistersAgree OpSchedule polyInstruction)
open Crypto.Poly1305.RISCV64 (Op)

example : BorrowedState.Equal x25519_mul.requirements := x25519_mul.equal

example {base} (c : Invocation base) :
    leftAddr c.cpu = c.cpu.reg 10#5 ∧ rightAddr c.cpu = c.cpu.reg 11#5 ∧
    resultAddr c.cpu = c.cpu.reg 12#5 ∧ (scratchRegion c.cpu).bytes = 64 ∧
    sailTransfer.specification.stepBound c = 232 := ⟨rfl, rfl, rfl, rfl, rfl⟩

example {base} (c : Invocation base) :
    (fieldRegion (resultAddr c.cpu)).Disjoint (fieldRegion (leftAddr c.cpu)) ∧
    (fieldRegion (resultAddr c.cpu)).Disjoint (fieldRegion (rightAddr c.cpu)) :=
  ⟨c.leftDisjoint, c.rightDisjoint⟩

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
      ¬(scratchRegion c.cpu).Contains p → out.1.mem.cells p = c.cpu.mem.cells p) ∧
    fieldValue (Crypto.X25519.Add.RISCV64.memoryWords out.1 (resultAddr c.cpu)).bytes =
      reference (inputA c.cpu).bytes (inputB c.cpu).bytes :=
  ⟨r.success, r.returnPc, r.saved _ (by decide), r.saved _ (by decide), r.saved _ (by decide),
    r.permissions, r.outside, r.fieldValue⟩

end RISCV64
end Crypto.X25519.Mul.Standard
