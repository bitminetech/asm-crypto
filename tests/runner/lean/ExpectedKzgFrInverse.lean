import Proofs.KzgFrInverse

open Crypto.Baseline
open Crypto.Kzg.FrSub (ScalarBytes modulus)
open Crypto.Kzg.FrInverse (decode inverseExponent)
open EthLib.Base.ByteOrder (ofLE)
open EthLib.Cryptography.Bls (Fr)

def InverseContract (input : ScalarBytes) (status : BitVec 64) (output : ScalarBytes) : Prop :=
  status = 0 ∧ ofLE output < modulus ∧ decode output = Fr.inverse (decode input)

example : inverseExponent = Fr.modulus - 2 := rfl

namespace Crypto.Kzg.FrInverse.Qualified.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.CallFrame (State)
open Crypto.ARM64.Linked (LinkedSchedule)

example : Stateless.Equal kzg_fr_inverse.requirements := kzg_fr_inverse.equal

example {base} (c : Invocation base) :
    (FrPow.ARM64.baseRegion c.child.cpu).base = c.cpu.readReg64 .x0 ∧
    (FrPow.ARM64.exponentRegion c.child.cpu).base = literal base ∧
    (FrPow.ARM64.resultRegion c.child.cpu).base = c.cpu.readReg64 .x1 ∧
    FrPow.ARM64.scratchRegion c.child.cpu = ⟨c.cpu.sp - 192, 192⟩ := by
  rw [c.childCPU]
  refine ⟨rfl, ?_, entered_result c.cpu, rfl⟩
  exact (entered_exponent c.cpu).trans (congrArg literal c.pc)

example {base} (c : Invocation base) (out : Arm64.State) (r : Result c out) :
    out.pc = c.cpu.readReg64 .lr ∧ out.status = .Running ∧ ModeledCPUABI c.cpu out ∧
    InverseContract (inputBytes c.cpu) (out.readReg64 .x0) (resultBytes c.cpu out) ∧
    (∀ p, (scope c).protected p → ¬(scope c).exclusive p → out.mem.cells p = c.cpu.mem.cells p) :=
  ⟨r.returnAddress, r.running, r.abi, ⟨r.success, r.canonical, r.decoded⟩, r.frame⟩

example {base} (c : Invocation base) (env : c.Environment) traces out profile cost
    (run : specification.costed c env profile traces out cost) :
    LinkedSchedule (imageAt base) env 0 c.cpu traces out ∧ cost = (traces.map profile).sum := run

example {base} (c : Invocation base) (env : c.Environment) (fpcr : BitVec 32) :
    ∃ out traces, FrPow.ARM64.FramedSchedule (imageAt base) env
      FrPow.ARM64.modelStep (FrPow.ARM64.modelEnvironment env) 0 ⟨c.cpu, fpcr⟩ traces ⟨out, fpcr⟩ ∧
      traces.length ≤ stepBound ∧ Result c out :=
  referenceWithFPCR c env fpcr

end Crypto.Kzg.FrInverse.Qualified.ARM64

namespace Crypto.Kzg.FrPow.X86_64.Inverse

open X86
open Crypto.X86_64 (savedReg Environment)

example : Stateless.Equal kzg_fr_inverse.requirements := kzg_fr_inverse.equal

example {base} (c : Invocation base) :
    (X86_64.inputArea c.child.cpu).base = c.cpu.regs.get .rdi ∧
    (X86_64.exponentInput c.child.cpu).base = exponentBase base ∧
    (X86_64.outputArea c.child.cpu).base = c.cpu.regs.get .rsi ∧
    X86_64.totalStack c.child.cpu = ⟨c.cpu.regs.get .rsp - 200, 200⟩ ∧
    X86_64.linkedReturn c.child.cpu = ⟨c.cpu.regs.get .rsp, 8⟩ := by
  rw [c.childCPU]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

example {base} (c : Invocation base) (out : Cpu) (r : Result c out) :
    out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8 ∧ out.ms = none ∧
    (∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧
    abiPlatform out = abiPlatform c.cpu ∧
    InverseContract (inputBytes c.cpu) (out.regs.get .rax) (resultBytes c.cpu out) ∧
    (∀ p, (scope c).protected p → ¬(scope c).exclusive p → out.mem.read p = c.cpu.mem.read p) :=
  ⟨r.pc, r.stack, r.live, r.saved, r.platform, ⟨r.status, r.canonical, r.decoded⟩, r.frame⟩

example {base} (c : Invocation base) (env : Environment (scope c)) traces out cost
    (run : specification.costed c env () traces out cost) :
    Scheduled base c.child.authority env 0 c.cpu traces out ∧ cost = traces.length := run

end Crypto.Kzg.FrPow.X86_64.Inverse

namespace Crypto.Kzg.FrPow.RISCV64.Inverse

open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrInverse.Qualified.RISCV64 (entered_exponent entered_result entered_saved entered_source exponentBase)

example : Stateless.Equal kzg_fr_inverse.requirements := kzg_fr_inverse.equal

example {base} (c : Invocation base) :
    (sourceArea c.child.cpu).base = c.cpu.reg 10 ∧ (exponentInput c.child.cpu).base = exponentBase base ∧
    (resultArea c.child.cpu).base = c.cpu.reg 11 ∧
    totalStack c.child.cpu = ⟨c.cpu.reg 2 - 288, 288⟩ := by
  rw [c.childCPU]
  refine ⟨entered_source _, (entered_exponent _).trans (congrArg exponentBase c.pc), entered_result _, ?_⟩
  unfold totalStack
  rw [entered_saved _ _ (by decide) (by decide)]
  rfl

example {base} (c : Invocation base) (out : CPU) (r : Result c out) :
    out.pc = c.cpu.reg 1 ∧ out.reg 2 = c.cpu.reg 2 ∧
    out.reg 3 = c.cpu.reg 3 ∧ out.reg 4 = c.cpu.reg 4 ∧
    (∀ i : Fin 13, out.reg (saved[i.val]?.getD 0) = c.cpu.reg (saved[i.val]?.getD 0)) ∧
    InverseContract (inputBytes c.cpu) (out.reg 10) (resultBytes c.cpu out) ∧
    (∀ p, (scope c).protected p → ¬(scope c).exclusive p → out.mem.cells p = c.cpu.mem.cells p) :=
  ⟨r.pc, r.stack, r.globalPointer, r.threadPointer, r.calleeSaved, ⟨r.status, r.canonical, r.decoded⟩, r.frame⟩

example {base} (c : Invocation base) (env : Environment c) (traces : List (List Access))
    (out : CPU × Machine) (run : specification.scheduled c env traces out) :
    SailRun env.schedule 0 env.machine c.cpu traces out.2 out.1 ∧
    StateAgrees out.2 out.1 ∧ SystemRegistersAgree env.machine out.2 := run

example {base} (c : Invocation base) (env : Environment c) (traces : List (List Access))
    (out : CPU × Machine) (profile : List Access → Nat) (cost : Nat)
    (run : specification.costed c env profile traces out cost) :
    (SailRun env.schedule 0 env.machine c.cpu traces out.2 out.1 ∧
    StateAgrees out.2 out.1 ∧ SystemRegistersAgree env.machine out.2) ∧ cost = (traces.map profile).sum := run

end Crypto.Kzg.FrPow.RISCV64.Inverse
