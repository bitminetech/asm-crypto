import Proofs.BlsG1AddAffineEqual

open Crypto.Baseline
open Crypto.BlsG1Double (pointRegion pointValue readPoint decode coordinates)
open EthLib.Cryptography.Bls (G1)

namespace Crypto.BlsG1AddAffine

private def sumAt (m : Arm64.Memory) (p q : BitVec 64) :=
  coordinates (G1.add (decode (readPoint m p)) (decodeAffine (readAffine m q)))

example (stage : Stage) (member : stage ∈ projectionStages ++ genericStages) :
    stage.left ≠ .temporary stage.output ∧ stage.right ≠ .temporary stage.output :=
  plan_disjoint stage member

namespace ARM64.Ambient

open Crypto.ARM64.Imported
open Crypto.BlsFp2MulNrStandard.ARM64 (framedStep framedAmbient)

example : Stateless.Equal bls_g1_add_affine.requirements :=
  Crypto.BlsG1AddAffine.ARM64.Ambient.bls_g1_add_affine.equal

example {base : BitVec 64} (c : Call base) :
    (pointRegion (c.cpu.readReg64 .x2)).Disjoint (pointRegion (c.cpu.readReg64 .x0)) ∧
    (pointRegion (c.cpu.readReg64 .x2)).Disjoint ⟨c.cpu.readReg64 .x1, 96⟩ ∧
    stackRegion c.cpu = ⟨c.cpu.sp - 1328#64, 1328⟩ ∧ specification.stepBound c = stepsBound :=
  ⟨c.disjoint false, c.disjoint true, rfl, rfl⟩

example {base : BitVec 64} (c : Call base) (t : Arm64.State) (r : specification.result c t) :
    t.readReg64 .x0 = 0 ∧
    pointValue t.mem (c.cpu.readReg64 .x2) =
      sumAt c.cpu.mem (c.cpu.readReg64 .x0) (c.cpu.readReg64 .x1) ∧
    BlsG1Double.ARM64.ReturnFacts c.cpu t ∧ t.readReg64 .x18 = c.cpu.readReg64 .x18 ∧
    t.vregs = c.cpu.vregs ∧ t.fpsr = c.cpu.fpsr ∧ t.tpidrEl0 = c.cpu.tpidrEl0 :=
  ⟨r.status, r.value, r.caller, r.platform⟩

example {base : BitVec 64} (c : Call base) (env : c.Environment)
    (events : List InstructionObservation) (out : Arm64.State)
    (path : specification.scheduled c env events out) :
    Crypto.ARM64.Linked.LinkedSchedule (fun i : Image => i.program base) env 0 c.cpu events out ∧
    (∀ fpcr, FramedSchedule base env framedStep (framedAmbient env) 0
      ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩) ∧
    ∃ serialOut, LinkedExecution base c.cpu events serialOut ∧
      ∀ p, ¬(scopeAt base c.cpu).exclusive p → serialOut.mem.cells p = c.cpu.mem.cells p :=
  path

end ARM64.Ambient

namespace RISCV64.Ambient

open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)

example : Stateless.Equal bls_g1_add_affine.requirements :=
  Crypto.BlsG1AddAffine.RISCV64.Ambient.bls_g1_add_affine.equal

example {base : BitVec 64} (c : Call base) :
    (pointRegion (c.cpu.reg 12)).Disjoint (pointRegion (c.cpu.reg 10)) ∧
    (pointRegion (c.cpu.reg 12)).Disjoint ⟨c.cpu.reg 11, 96⟩ ∧
    stackRegion c.cpu = ⟨c.cpu.reg 2 - 1408#64, 1408⟩ ∧ specification.stepBound c = traceBound :=
  ⟨c.disjoint false, c.disjoint true, rfl, rfl⟩

example {base : BitVec 64} (c : Call base) (t : CPU) (r : specification.result c t) :
    t.reg 10 = 0 ∧ pointValue t.mem (c.cpu.reg 12) = sumAt c.cpu.mem (c.cpu.reg 10) (c.cpu.reg 11) ∧
    BlsG1Double.RISCV64.ReturnFacts c.cpu t ∧ t.reg 3 = c.cpu.reg 3 ∧ t.reg 4 = c.cpu.reg 4 :=
  ⟨r.status, r.value, r.caller, r.platform⟩

example {base : BitVec 64} (c : Call base) (env : c.Environment)
    (events : List (List Access)) (out : CPU) (path : specification.scheduled c env events out) :
    (∃ machine, SailRun env.schedule 0 env.machine c.cpu events machine out ∧
      StateAgrees machine out ∧ SystemRegistersAgree env.machine machine) ∧
    ∃ serialOut, Path c.cpu c.cpu events serialOut ∧
      ∀ p, ¬(scopeAt c.cpu).exclusive p → serialOut.mem.cells p = c.cpu.mem.cells p :=
  path

end RISCV64.Ambient

namespace X86_64.Ambient

open X86
open Crypto.X86_64 (Event byteView savedReg platformState)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)

example : Stateless.Equal bls_g1_add_affine.requirements :=
  Crypto.BlsG1AddAffine.X86_64.Ambient.bls_g1_add_affine.equal

example {base : Val} (c : Call base) :
    (pointRegion (c.cpu.regs.get .rdx)).Disjoint (pointRegion (c.cpu.regs.get .rdi)) ∧
    (pointRegion (c.cpu.regs.get .rdx)).Disjoint ⟨c.cpu.regs.get .rsi, 96⟩ ∧
    stackRegion c.cpu = ⟨c.cpu.regs.get .rsp - 1288#64, 1288⟩ ∧ specification.stepBound c = traceBound :=
  ⟨c.disjoint false, c.disjoint true, rfl, rfl⟩

example {base : Val} (c : Call base) (t : Cpu) (r : specification.result c t) :
    t.regs.get .rax = 0 ∧ pointValue (byteView t.mem) (c.cpu.regs.get .rdx) =
      sumAt (byteView c.cpu.mem) (c.cpu.regs.get .rdi) (c.cpu.regs.get .rsi) ∧
    t.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    t.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    (∀ i : Fin 6, t.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧
    t.ms = none ∧ platformState t = platformState c.cpu :=
  ⟨r.status, r.value, r.pc, r.stack, r.saved, r.live, r.platform⟩

example {base : Val} (c : Call base) (env : c.Environment)
    (events : List Event) (out : Cpu) (path : specification.scheduled c env events out) :
    LinkedSchedule (family base) c.authority env 0 c.cpu events out ∧
    ∃ serialOut, LinkedReplay (family base) c.authority c.cpu events serialOut ∧
      ∀ p, ¬(scopeAt base c.cpu).exclusive p → serialOut.mem.read p = c.cpu.mem.read p :=
  path

end X86_64.Ambient

namespace X86_64.ADX.Ambient

open X86
open Crypto.X86_64 (Event byteView savedReg platformState)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)

example : Stateless.Equal bls_g1_add_affine.requirements :=
  Crypto.BlsG1AddAffine.X86_64.ADX.Ambient.bls_g1_add_affine.equal

example {base : Val} (c : Call base) :
    (pointRegion (c.cpu.regs.get .rdx)).Disjoint (pointRegion (c.cpu.regs.get .rdi)) ∧
    (pointRegion (c.cpu.regs.get .rdx)).Disjoint ⟨c.cpu.regs.get .rsi, 96⟩ ∧
    stackRegion c.cpu = ⟨c.cpu.regs.get .rsp - 1288#64, 1288⟩ ∧ specification.stepBound c = traceBound :=
  ⟨c.disjoint false, c.disjoint true, rfl, rfl⟩

example {base : Val} (c : Call base) (t : Cpu) (r : specification.result c t) :
    t.regs.get .rax = 0 ∧ pointValue (byteView t.mem) (c.cpu.regs.get .rdx) =
      sumAt (byteView c.cpu.mem) (c.cpu.regs.get .rdi) (c.cpu.regs.get .rsi) ∧
    t.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    t.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    (∀ i : Fin 6, t.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧
    t.ms = none ∧ platformState t = platformState c.cpu :=
  ⟨r.status, r.value, r.pc, r.stack, r.saved, r.live, r.platform⟩

example {base : Val} (c : Call base) (env : c.Environment)
    (events : List Event) (out : Cpu) (path : specification.scheduled c env events out) :
    LinkedSchedule (family base) c.authority env 0 c.cpu events out ∧
    ∃ serialOut, LinkedReplay (family base) c.authority c.cpu events serialOut ∧
      ∀ p, ¬(scopeAt base c.cpu).exclusive p → serialOut.mem.read p = c.cpu.mem.read p :=
  path

end X86_64.ADX.Ambient

end Crypto.BlsG1AddAffine
