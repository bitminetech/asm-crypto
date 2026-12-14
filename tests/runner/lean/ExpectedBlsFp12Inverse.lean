import Proofs.BlsFp12InverseEqual

open Crypto.Baseline
open Crypto.BlsFp12Mul (fromFp12 toFp12 element values)
open EthLib.Cryptography.Bls (Fp12)

namespace Crypto.BlsFp12Inverse

private def inverseAtInput (m : Arm64.Memory) (p : BitVec 64) :=
  fromFp12 (Fp12.inverse (toFp12 (element m p)))

example (rv : Bool) : initialized [] (planFor rv) = true := plan_initialized_and_disjoint rv

namespace ARM64.Ambient

open Crypto.ARM64.Imported
open Crypto.BlsFp2MulNrStandard.ARM64 (framedStep framedAmbient)

example : Stateless.Equal bls_fp12_inverse.requirements :=
  Crypto.BlsFp12Inverse.ARM64.Ambient.bls_fp12_inverse.equal

example {base : BitVec 64} (c : Invocation base) :
    Region.Disjoint ⟨c.cpu.readReg64 .x0, 576⟩ ⟨c.cpu.readReg64 .x1, 576⟩ ∧
    frame c.cpu = ⟨c.cpu.sp - 2416#64, 2416⟩ ∧ specification.stepBound c = instructionBound :=
  ⟨c.inputOutput, rfl, rfl⟩

example {base : BitVec 64} (c : Invocation base) (t : Arm64.State) (r : specification.result c t) :
    t.readReg64 .x0 = 0 ∧
    values t.mem (c.cpu.readReg64 .x1) = inverseAtInput c.cpu.mem (c.cpu.readReg64 .x0) ∧
    t.pc = c.cpu.readReg64 .lr ∧ ModeledCPUABI c.cpu t ∧ t.status = .Running :=
  ⟨r.status, r.value, r.returns, r.abi, r.live⟩

example {base : BitVec 64} (c : Invocation base) (env : Environment c)
    (events : List InstructionObservation) (out : Arm64.State)
    (path : specification.scheduled c env events out) :
    Crypto.ARM64.Linked.LinkedSchedule (imageAt base) env 0 c.cpu events out ∧
    (∀ fpcr, FramedSchedule base env framedStep (framedAmbient env) 0
      ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩) ∧
    ∃ serialOut, Crypto.ARM64.Linked.LinkedExecution (imageAt base) c.cpu events serialOut ∧
      ∀ p, ¬(scope base c.cpu).exclusive p → serialOut.mem.cells p = c.cpu.mem.cells p :=
  path

end ARM64.Ambient

namespace RISCV64.Ambient

open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.SailPort

example : Stateless.Equal bls_fp12_inverse.requirements :=
  Crypto.BlsFp12Inverse.RISCV64.Ambient.bls_fp12_inverse.equal

example {base : BitVec 64} (c : Call base) :
    Region.Disjoint ⟨c.cpu.reg 10, 576⟩ ⟨c.cpu.reg 11, 576⟩ ∧
    frame c.cpu = ⟨c.cpu.reg 2 - 2528#64, 2528⟩ ∧ specification.stepBound c = instructionBound :=
  ⟨c.inputOutput, rfl, rfl⟩

example {base : BitVec 64} (c : Call base) (t : CPU) (r : specification.result c t) :
    t.reg 10 = 0 ∧ values t.mem (c.cpu.reg 11) = inverseAtInput c.cpu.mem (c.cpu.reg 10) ∧
    t.pc = c.cpu.reg 1 ∧ t.reg 2 = c.cpu.reg 2 ∧ t.reg 1 = c.cpu.reg 1 ∧ Kept c.cpu t ∧
    t.reg 3 = c.cpu.reg 3 ∧ t.reg 4 = c.cpu.reg 4 :=
  ⟨r.status, r.value, r.returns, r.stack, r.link, r.regs, r.regs 3 (by decide), r.regs 4 (by decide)⟩

example {base : BitVec 64} (c : Call base) (env : c.Environment)
    (events : List (List Access)) (out : CPU) (path : specification.scheduled c env events out) :
    (∃ machine, SailPath env.schedule (BlsFp6Inverse.RISCV64.inverseBase (nested c.cpu)) 0 env.machine c.cpu events machine out ∧
      StateAgrees machine out ∧ SystemRegistersAgree env.machine machine) ∧
    ∃ serialOut, FullPath c.cpu c.cpu events serialOut ∧
      ∀ p, ¬(scope c.cpu).exclusive p → serialOut.mem.cells p = c.cpu.mem.cells p :=
  path

end RISCV64.Ambient

namespace X86_64.Ambient

open X86
open Crypto.X86_64 (Event byteView savedReg platformState)

example : Stateless.Equal bls_fp12_inverse.requirements :=
  Crypto.BlsFp12Inverse.X86_64.Ambient.bls_fp12_inverse.equal

example : Stateless.Equal ADX.Ambient.bls_fp12_inverse.requirements :=
  Crypto.BlsFp12Inverse.X86_64.ADX.Ambient.bls_fp12_inverse.equal

variable [FeatureProfile]

example {base : Val} (c : Call base) :
    Region.Disjoint ⟨c.cpu.regs.get .rdi, 576⟩ ⟨c.cpu.regs.get .rsi, 576⟩ ∧
    frame c.cpu = ⟨c.cpu.regs.get .rsp - 2344#64, 2344⟩ ∧ specification.stepBound c = instructionBound :=
  ⟨c.inputOutput, rfl, rfl⟩

example {base : Val} (c : Call base) (t : Cpu) (r : specification.result c t) :
    t.regs.get .rax = 0 ∧ values (byteView t.mem) (c.cpu.regs.get .rsi) =
      inverseAtInput (byteView c.cpu.mem) (c.cpu.regs.get .rdi) ∧
    t.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    t.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    (∀ i : Fin 6, t.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧
    t.ms = none ∧ platformState t = platformState c.cpu :=
  ⟨r.status, r.value, r.returns, r.stack, r.saved, r.live, r.platform⟩

example {base : Val} (c : Call base) (env : c.Environment)
    (events : List Event) (out : Cpu) (path : specification.scheduled c env events out) :
    ScheduledPath c.cpu c.authority env 0 c.cpu events out ∧
    ∃ serialOut, Path c.cpu c.authority c.cpu events serialOut ∧
      ∀ p, ¬(scope c.cpu).exclusive p → serialOut.mem.read p = c.cpu.mem.read p :=
  path

end X86_64.Ambient

end Crypto.BlsFp12Inverse
