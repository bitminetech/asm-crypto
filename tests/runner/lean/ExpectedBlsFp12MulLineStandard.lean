import Proofs.BlsFp12MulLineStandardEqual

open Crypto.Baseline
open Crypto.BlsFp6Neg (readFp6)
open Crypto.BlsFp6Mul (toFp6)
open Crypto.BlsFp12Mul (fromFp12)
open EthLib.Cryptography.Bls (Fp12)

namespace Crypto.BlsFp12MulLineStandard

private def element (m : Arm64.Memory) (p : BitVec 64) : Fp12 :=
  ⟨toFp6 (readFp6 m p).bytes, toFp6 (readFp6 m (p + 288#64)).bytes⟩

private def lineAt (m : Arm64.Memory) (p : BitVec 64) : Fp12 :=
  let v := toFp6 (readFp6 m p).bytes
  ⟨⟨v.c0, v.c1, EthLib.Cryptography.Fp2.zero⟩,
   ⟨EthLib.Cryptography.Fp2.zero, v.c2, EthLib.Cryptography.Fp2.zero⟩⟩

private def resultAt (m : Arm64.Memory) (p : BitVec 64) :=
  ((readFp6 m p).values, (readFp6 m (p + 288#64)).values)

example : plan.all Site.disjoint = true := plan_disjoint
example : initialized [] plan = true := plan_initialized

namespace ARM64.Ambient

open Crypto.ARM64.Imported
open Crypto.BlsFp2MulNrStandard.ARM64 (framedStep framedAmbient)

example : Stateless.Equal bls_fp12_mul_line.requirements :=
  Crypto.BlsFp12MulLineStandard.ARM64.Ambient.bls_fp12_mul_line.equal

example {base : BitVec 64} (c : Invocation base) :
    Region.Disjoint ⟨c.cpu.readReg64 .x0, 288⟩ ⟨c.cpu.readReg64 .x2, 576⟩ ∧
    Region.Disjoint ⟨c.cpu.readReg64 .x0 + 288#64, 288⟩ ⟨c.cpu.readReg64 .x2, 576⟩ ∧
    Region.Disjoint ⟨c.cpu.readReg64 .x1, 288⟩ ⟨c.cpu.readReg64 .x2, 576⟩ ∧
    frame c.cpu = ⟨c.cpu.sp - 1744#64, 1744⟩ ∧ specification.stepBound c = instructionBound :=
  ⟨c.inputOutput 0, c.inputOutput 1, c.inputOutput 2, rfl, rfl⟩

example {base : BitVec 64} (c : Invocation base) (t : Arm64.State) (r : specification.result c t) :
    t.readReg64 .x0 = 0 ∧
    resultAt t.mem (c.cpu.readReg64 .x2) =
      fromFp12 (Fp12.mul (element c.cpu.mem (c.cpu.readReg64 .x0)) (lineAt c.cpu.mem (c.cpu.readReg64 .x1))) ∧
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

example : Stateless.Equal bls_fp12_mul_line.requirements :=
  Crypto.BlsFp12MulLineStandard.RISCV64.Ambient.bls_fp12_mul_line.equal

example {base : BitVec 64} (c : Call base) :
    Region.Disjoint ⟨c.cpu.reg 10, 288⟩ ⟨c.cpu.reg 12, 576⟩ ∧
    Region.Disjoint ⟨c.cpu.reg 10 + 288#64, 288⟩ ⟨c.cpu.reg 12, 576⟩ ∧
    Region.Disjoint ⟨c.cpu.reg 11, 288⟩ ⟨c.cpu.reg 12, 576⟩ ∧
    frame c.cpu = ⟨c.cpu.reg 2 - 1840#64, 1840⟩ ∧ specification.stepBound c = instructionBound :=
  ⟨c.inputOutput 0, c.inputOutput 1, c.inputOutput 2, rfl, rfl⟩

example {base : BitVec 64} (c : Call base) (t : CPU) (r : specification.result c t) :
    t.reg 10 = 0 ∧ resultAt t.mem (c.cpu.reg 12) =
      fromFp12 (Fp12.mul (element c.cpu.mem (c.cpu.reg 10)) (lineAt c.cpu.mem (c.cpu.reg 11))) ∧
    t.pc = c.cpu.reg 1 ∧ t.reg 2 = c.cpu.reg 2 ∧ t.reg 1 = c.cpu.reg 1 ∧ Kept c.cpu t ∧
    t.reg 3 = c.cpu.reg 3 ∧ t.reg 4 = c.cpu.reg 4 :=
  ⟨r.status, r.value, r.returns, r.stack, r.link, r.regs, r.regs 3 (by decide), r.regs 4 (by decide)⟩

example {base : BitVec 64} (c : Call base) (env : c.Environment)
    (events : List (List Access)) (out : CPU) (path : specification.scheduled c env events out) :
    (∃ machine, Crypto.P256.ModAdd.RISCV64.Linked.SailRun env.schedule 0 env.machine c.cpu events machine out ∧
      StateAgrees machine out ∧ SystemRegistersAgree env.machine machine) ∧
    ∃ serialOut, FullPath c.cpu c.cpu events serialOut ∧
      ∀ p, ¬(scope c.cpu).exclusive p → serialOut.mem.cells p = c.cpu.mem.cells p :=
  path

end RISCV64.Ambient

namespace X86_64.Ambient

open X86
open Crypto.X86_64 (Event byteView savedReg platformState)

example : Stateless.Equal bls_fp12_mul_line.requirements :=
  Crypto.BlsFp12MulLineStandard.X86_64.Ambient.bls_fp12_mul_line.equal

example : Stateless.Equal ADX.Ambient.bls_fp12_mul_line.requirements :=
  Crypto.BlsFp12MulLineStandard.X86_64.ADX.Ambient.bls_fp12_mul_line.equal

variable [FeatureProfile]

example {base : Val} (c : Call base) :
    Region.Disjoint ⟨c.cpu.regs.get .rdi, 288⟩ ⟨c.cpu.regs.get .rdx, 576⟩ ∧
    Region.Disjoint ⟨c.cpu.regs.get .rdi + 288#64, 288⟩ ⟨c.cpu.regs.get .rdx, 576⟩ ∧
    Region.Disjoint ⟨c.cpu.regs.get .rsi, 288⟩ ⟨c.cpu.regs.get .rdx, 576⟩ ∧
    frame c.cpu = ⟨c.cpu.regs.get .rsp - 1704#64, 1704⟩ ∧ specification.stepBound c = instructionBound :=
  ⟨c.inputOutput 0, c.inputOutput 1, c.inputOutput 2, rfl, rfl⟩

example {base : Val} (c : Call base) (t : Cpu) (r : specification.result c t) :
    t.regs.get .rax = 0 ∧ resultAt (byteView t.mem) (c.cpu.regs.get .rdx) =
      fromFp12 (Fp12.mul (element (byteView c.cpu.mem) (c.cpu.regs.get .rdi)) (lineAt (byteView c.cpu.mem) (c.cpu.regs.get .rsi))) ∧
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

end Crypto.BlsFp12MulLineStandard
