import Proofs.BlsG2NegEqual

set_option maxRecDepth 24000

open Crypto.Baseline
open Crypto.BlsG2Neg

example (p : Point) :
    ethlibReference p =
      let r := EthLib.Cryptography.Bls.G2.neg (decode p)
      (encodeCoordinate r.x, encodeCoordinate r.y, encodeCoordinate r.z) := rfl

example (p : Point) (valid : Valid p) :
    (representatives p.x, Crypto.BlsFp2Neg.reference p.y, representatives p.z) =
      ethlibReference p := reference_eq_ethlib p valid

namespace Crypto.BlsG2Neg.ARM64

example : Stateless.Equal bls_g2_neg.requirements := bls_g2_neg.equal

example {base} (c : AmbientInvocation base) :
    inputAddress c.cpu = c.cpu.readReg64 .x0 ∧ outputAddress c.cpu = c.cpu.readReg64 .x1 ∧
    (pointRegion (inputAddress c.cpu)).bytes = 288 ∧ (pointRegion (outputAddress c.cpu)).bytes = 288 ∧
    (pointRegion (inputAddress c.cpu)).Disjoint (pointRegion (outputAddress c.cpu)) ∧
    (frameRegion c.cpu).bytes = 96 ∧ specification.stepBound c = 107 :=
  ⟨rfl, rfl, rfl, rfl, c.pointsDisjoint, rfl, rfl⟩

example {base} (c : AmbientInvocation base) (out : Arm64.State) (r : specification.result c out) :
    out.readReg64 .x0 = 0#64 ∧
    EthLibResult (pointAt c.cpu.mem (inputAddress c.cpu)) (pointAt out.mem (outputAddress c.cpu)) ∧
      Valid (pointAt out.mem (outputAddress c.cpu)) ∧ out.pc = c.cpu.readReg64 .lr ∧ out.sp = c.cpu.sp :=
  ⟨r.statusCode, r.ethlib, output_canonical c.inputPoint r.value, r.returns, r.stack⟩

example {base} (c : AmbientInvocation base) (env : c.Environment) trace (out : Arm64.State)
    (run : specification.scheduled c env trace out) :
    (Crypto.ARM64.Linked.LinkedSchedule (linkedImage base) env 0 c.cpu trace out) ∧
      ∃ serial, Crypto.ARM64.Linked.LinkedExecution (linkedImage base) c.cpu trace serial ∧
        ∀ p, ¬(scope base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p := run

end Crypto.BlsG2Neg.ARM64

namespace Crypto.BlsG2Neg.X86_64
open Crypto.X86_64 (byteView)

example : Stateless.Equal bls_g2_neg.requirements := bls_g2_neg.equal

example {base} (c : Invocation base) :
    source c.cpu = c.cpu.regs.get .rdi ∧ destination c.cpu = c.cpu.regs.get .rsi ∧
    (pointRegion (source c.cpu)).bytes = 288 ∧ (pointRegion (destination c.cpu)).bytes = 288 ∧
    (pointRegion (source c.cpu)).Disjoint (pointRegion (destination c.cpu)) ∧
    (frameRegion c.cpu).bytes = 128 ∧ (returnRegion c.cpu).bytes = 8 ∧ specification.stepBound c = 217 :=
  ⟨rfl, rfl, rfl, rfl, c.pointsDisjoint, rfl, rfl, rfl⟩

example {base} (c : Invocation base) (out : X86.Cpu) (r : Result c out) :
    out.regs.get .rax = 0#64 ∧
    EthLibResult (pointAt (byteView c.cpu.mem) (source c.cpu)) (pointAt (byteView out.mem) (destination c.cpu)) ∧
    Valid (pointAt (byteView out.mem) (destination c.cpu)) ∧
    out.rip = c.cpu.mem.readSize .q (stack c.cpu) ∧ out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 :=
  ⟨r.statusCode, r.ethlib, output_canonical c.point r.reference, r.returns, r.stack⟩

example {base} (c : Invocation base) (p : X86.Val) :
    (c.authority.readable p → c.callerAuthority.readable p) ∧
    (c.authority.writable p → c.callerAuthority.writable p) ∧
    (c.authority.executable p → c.callerAuthority.executable p) :=
  ⟨fun h => h.1, fun h => h.1, fun h => h.1⟩

end Crypto.BlsG2Neg.X86_64

namespace Crypto.BlsG2Neg.RISCV64
open Crypto.RISCV64 (CPU Access Reg)
open Crypto.RISCV64.SailPort (StateAgrees SystemRegistersAgree)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)

example : Stateless.Equal bls_g2_neg.requirements := bls_g2_neg.equal

example {base} (c : AmbientInvocation base) :
    source c.cpu = c.cpu.reg 10#5 ∧ destination c.cpu = c.cpu.reg 11#5 ∧
    (pointRegion (source c.cpu)).bytes = 288 ∧ (pointRegion (destination c.cpu)).bytes = 288 ∧
    (pointRegion (source c.cpu)).Disjoint (pointRegion (destination c.cpu)) ∧
    (frameRegion c.cpu).bytes = 224 ∧ specification.stepBound c = 359 :=
  ⟨rfl, rfl, rfl, rfl, c.pointsDisjoint, rfl, rfl⟩

example {base} (c : AmbientInvocation base) (out : CPU) (r : AmbientResult c out) :
    out.reg 10#5 = 0#64 ∧
    EthLibResult (pointAt c.cpu.mem (source c.cpu)) (pointAt out.mem (destination c.cpu)) ∧
    Valid (pointAt out.mem (destination c.cpu)) ∧
    out.pc = c.cpu.reg 1#5 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧
    (∀ reg ∈ ([3#5, 4#5] : List Reg), out.reg reg = c.cpu.reg reg) :=
  ⟨r.statusCode, r.ethlib, output_canonical c.point r.value, r.returns, r.stack, r.fixed⟩

example {base} (c : AmbientInvocation base) (env : c.Environment) trace (out : EndState)
    (run : specification.scheduled c env trace out) :
    SystemRegistersAgree env.machine out.2 ∧ StateAgrees out.2 out.1 ∧
      ∃ m₁ m₂ s₁ s₂, ∃ (early middle late : List (List Access)),
        PolySail env.schedule 0 env.machine c.cpu early m₁ s₁ ∧
        SailRun env.schedule early.length m₁ s₁ middle m₂ s₂ ∧
        PolySail env.schedule (early.length + middle.length) m₂ s₂ late out.2 out.1 ∧
        trace = early ++ middle ++ late := ⟨run.1, run.2.1, run.2.2.1⟩

end Crypto.BlsG2Neg.RISCV64
