import Proofs.BlsFp2NegStandardEqual

set_option maxRecDepth 24000

open Crypto.Baseline
open Crypto.BlsFp2NegStandard
open Crypto.BlsFp2Add (Element)
open EthLib.Base.ByteOrder (ofLE)
open EthLib.Cryptography.Bls (Fp2)

example (a : Element) :
    ethlibReference a =
      let r : Fp2 := EthLib.Cryptography.Fp2.neg ⟨toFp (ofLE a.c0), toFp (ofLE a.c1)⟩
      (fromFp r.c0, fromFp r.c1) := rfl

example (a : Element) (lo : ofLE a.c0 < Crypto.BlsFpNeg.modulus)
    (hi : ofLE a.c1 < Crypto.BlsFpNeg.modulus) :
    reference a = ethlibReference a :=
  reference_eq_ethlib a lo hi

namespace Crypto.BlsFp2NegStandard.ARM64
example : Stateless.Equal bls_fp2_neg.requirements := bls_fp2_neg.equal

example {base} (c : AmbientInvocation base) :
    resultAddr c.cpu = c.cpu.readReg64 .x1 ∧ leftAddr c.cpu = c.cpu.readReg64 .x0 ∧
    (fieldRegion (leftAddr c.cpu)).bytes = 96 ∧ (fieldRegion (resultAddr c.cpu)).bytes = 96 ∧
    (scopeAt base c.cpu).exclusive = (fieldRegion (resultAddr c.cpu)).Contains ∧
    specification.stepBound c = 60 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

example {base} (c : AmbientInvocation base) (out : Arm64.State) (r : AmbientResult c out) :
    out.readReg64 .x0 = 0#64 ∧
    (readCoefficients out.mem (resultAddr c.cpu)).values = ethlibReference (leftInput c.cpu).bytes ∧
    (fieldRegion (resultAddr c.cpu)).Disjoint (fieldRegion (leftAddr c.cpu)) ∧
    out.pc = c.cpu.readReg64 .lr ∧ Crypto.ARM64.Imported.ModeledCPUABI c.cpu out :=
  ⟨r.statusCode, r.fieldValue, c.leftDisjoint, r.returns, r.abi⟩

example {base} (c : AmbientInvocation base) (env : c.Environment) trace out
    (run : specification.scheduled c env trace out) :
    Crypto.ARM64.Linked.LinkedSchedule (linkedImage base) env 0 c.cpu trace out ∧
      ∃ serial, Crypto.ARM64.Linked.LinkedExecution (linkedImage base) c.cpu trace serial ∧
        ∀ p, ¬(scopeAt base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p :=
  run
end Crypto.BlsFp2NegStandard.ARM64

namespace Crypto.BlsFp2NegStandard.X86_64
example : Stateless.Equal bls_fp2_neg.requirements := bls_fp2_neg.equal

example {base} (c : Invocation base) :
    (destination c.cpu).base = c.cpu.regs.get .rsi ∧ (left c.cpu).base = c.cpu.regs.get .rdi ∧
    (left c.cpu).bytes = 96 ∧ (destination c.cpu).bytes = 96 ∧
    (scratch c.cpu).bytes = 64 ∧ (outerLink c.cpu).bytes = 8 ∧
    specification.stepBound c = 97 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

example {base} (c : Invocation base) (out : X86.Cpu) (r : Result c out) :
    out.regs.get .rax = 0#64 ∧
    (readCoefficients out (destination c.cpu).base).values =
      ethlibReference (readCoefficients c.cpu (left c.cpu).base).bytes ∧
    (destination c.cpu).Disjoint (left c.cpu) ∧
    out.rip = c.cpu.mem.readSize .q (outerLink c.cpu).base ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 :=
  ⟨r.status, r.fieldValue, c.boundary.leftDisjoint, r.returns, r.stack⟩

example {base} (c : Invocation base) (env : c.Environment) trace out
    (run : specification.scheduled c env trace out) :
    ∃ serial : X86.Cpu, ∀ p, ¬(scopeAt c.cpu).exclusive p → serial.mem.read p = c.cpu.mem.read p := by
  obtain ⟨serial, _, frame⟩ := run.2
  exact ⟨serial, frame⟩
end Crypto.BlsFp2NegStandard.X86_64

namespace Crypto.BlsFp2NegStandard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort (Machine StateAgrees SystemRegistersAgree)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)

example : Stateless.Equal bls_fp2_neg.requirements := bls_fp2_neg.equal

example {base} (c : AmbientInvocation base) :
    (destination c.cpu).base = c.cpu.reg 11#5 ∧ (left c.cpu).base = c.cpu.reg 10#5 ∧
    (left c.cpu).bytes = 96 ∧ (destination c.cpu).bytes = 96 ∧
    (stack c.cpu).bytes = 112 ∧ sailTransfer.specification.stepBound c = 175 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

example {base} (c : AmbientInvocation base) (out : CPU) (r : AmbientResult c out) :
    out.reg 10#5 = 0#64 ∧
    (readCoefficients out.mem (destination c.cpu).base).values =
      ethlibReference (readCoefficients c.cpu.mem (left c.cpu).base).bytes ∧
    (destination c.cpu).Disjoint (left c.cpu) ∧
    out.pc = c.cpu.reg 1#5 ∧ out.reg 2#5 = c.cpu.reg 2#5 :=
  ⟨r.statusCode, r.fieldValue, c.boundary.disjointInput, r.returns, r.stack⟩

example {base} (c : AmbientInvocation base) (env : SailEnvironment c) trace (out : CPU × Machine)
    (run : sailTransfer.specification.scheduled c env trace out) :
    SailRun env.legacy.schedule 0 env.machine c.cpu trace out.2 out.1 ∧
      StateAgrees out.2 out.1 ∧ SystemRegistersAgree env.machine out.2 :=
  run.2

end Crypto.BlsFp2NegStandard.RISCV64
