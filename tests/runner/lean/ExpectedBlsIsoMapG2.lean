import Proofs.BlsIsoMapG2Equal

open Crypto.Baseline
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp6Mul (fromFp2 toFp2)
open EthLib.Cryptography.Bls.HashToCurve (isoMapG2)

namespace Crypto.BlsIsoMapG2

private def mapped (m : Arm64.Memory) (p : BitVec 64) :=
  let x := toFp2 (readFp2 m p).values
  let y := toFp2 (readFp2 m (p + 96#64)).values
  let q := isoMapG2 x y
  (fromFp2 q.x, fromFp2 q.y, fromFp2 q.z)

private def tripleAt (m : Arm64.Memory) (p : BitVec 64) :=
  ((readFp2 m p).values, (readFp2 m (p + 96#64)).values, (readFp2 m (p + 192#64)).values)

private theorem outputAddress (l : Layout) :
    (Operand.work 5).address l = l.resultBase := by
  change l.resultBase + 0#64 = _
  rw [BitVec.add_zero]

private theorem inputAddress (l : Layout) :
    (Operand.input .x).address l = l.inputBase false := by
  change l.inputBase false + 0#64 = _
  rw [BitVec.add_zero]

example : plan.all Site.disjoint = true := plan_disjoint
example : initialized [] plan = true := plan_initialized

namespace ARM64.Ambient

open Crypto.ARM64.Imported
open Crypto.BlsFp2MulNrStandard.ARM64 (framedStep framedAmbient)

example : Stateless.Equal bls_iso_map_g2.requirements :=
  Crypto.BlsIsoMapG2.ARM64.Ambient.bls_iso_map_g2.equal

example {base : BitVec 64} (c : Invocation base) :
    Region.Disjoint ⟨c.cpu.readReg64 .x0, 192⟩ ⟨c.cpu.readReg64 .x1, 288⟩ ∧
    frame c.cpu = ⟨c.cpu.sp - 1744#64, 1744⟩ ∧ specification.stepBound c = instructionBound :=
  ⟨c.inputOutput false, rfl, rfl⟩

example {base : BitVec 64} (c : Invocation base) (t : Arm64.State) (r : specification.result c t) :
    t.readReg64 .x0 = 0 ∧
    tripleAt t.mem (c.cpu.readReg64 .x1) = mapped c.cpu.mem (c.cpu.readReg64 .x0) ∧
    t.pc = c.cpu.readReg64 .lr ∧ ModeledCPUABI c.cpu t ∧ t.status = .Running :=
  by
    have h := r.value
    change (read (layout c.cpu) t.mem (.work 5), read (layout c.cpu) t.mem (.work 6),
      read (layout c.cpu) t.mem (.work 7)) =
      referenceValue (read (layout c.cpu) c.cpu.mem (.input .x))
        (read (layout c.cpu) c.cpu.mem (.input .y)) at h
    change ((readFp2 t.mem ((Operand.work 5).address (layout c.cpu))).values,
      (readFp2 t.mem ((Operand.work 6).address (layout c.cpu))).values,
      (readFp2 t.mem ((Operand.work 7).address (layout c.cpu))).values) =
      referenceValue (readFp2 c.cpu.mem ((Operand.input .x).address (layout c.cpu))).values
        (readFp2 c.cpu.mem ((Operand.input .y).address (layout c.cpu))).values at h
    rw [outputAddress, inputAddress] at h
    exact ⟨r.status, h, r.returns, r.abi, r.live⟩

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

example : Stateless.Equal bls_iso_map_g2.requirements :=
  Crypto.BlsIsoMapG2.RISCV64.Ambient.bls_iso_map_g2.equal

example {base : BitVec 64} (c : Call base) :
    Region.Disjoint ⟨c.cpu.reg 10, 192⟩ ⟨c.cpu.reg 11, 288⟩ ∧
    frame c.cpu = ⟨c.cpu.reg 2 - 1840#64, 1840⟩ ∧ specification.stepBound c = instructionBound :=
  ⟨c.inputOutput false, rfl, rfl⟩

example {base : BitVec 64} (c : Call base) (t : CPU) (r : specification.result c t) :
    t.reg 10 = 0 ∧ tripleAt t.mem (c.cpu.reg 11) = mapped c.cpu.mem (c.cpu.reg 10) ∧
    t.pc = c.cpu.reg 1 ∧ t.reg 2 = c.cpu.reg 2 ∧ t.reg 1 = c.cpu.reg 1 ∧ Kept c.cpu t ∧
    t.reg 3 = c.cpu.reg 3 ∧ t.reg 4 = c.cpu.reg 4 :=
  by
    have h := r.value
    change (read (layout c.cpu) t.mem (.work 5), read (layout c.cpu) t.mem (.work 6),
      read (layout c.cpu) t.mem (.work 7)) =
      referenceValue (read (layout c.cpu) c.cpu.mem (.input .x))
        (read (layout c.cpu) c.cpu.mem (.input .y)) at h
    change ((readFp2 t.mem ((Operand.work 5).address (layout c.cpu))).values,
      (readFp2 t.mem ((Operand.work 6).address (layout c.cpu))).values,
      (readFp2 t.mem ((Operand.work 7).address (layout c.cpu))).values) =
      referenceValue (readFp2 c.cpu.mem ((Operand.input .x).address (layout c.cpu))).values
        (readFp2 c.cpu.mem ((Operand.input .y).address (layout c.cpu))).values at h
    rw [outputAddress, inputAddress] at h
    exact ⟨r.status, h, r.returns, r.stack, r.link, r.regs, r.regs 3 (by decide), r.regs 4 (by decide)⟩

example {base : BitVec 64} (c : Call base) (env : c.Environment)
    (events : List (List Access)) (out : CPU) (path : specification.scheduled c env events out) :
    (∃ machine, SailPath env.schedule (inverseBase c.cpu) 0 env.machine c.cpu events machine out ∧
      StateAgrees machine out ∧ SystemRegistersAgree env.machine machine) ∧
    ∃ serialOut, FullPath c.cpu c.cpu events serialOut ∧
      ∀ p, ¬(scope c.cpu).exclusive p → serialOut.mem.cells p = c.cpu.mem.cells p :=
  path

end RISCV64.Ambient

namespace X86_64.Ambient

open X86
open Crypto.X86_64 (Event byteView savedReg platformState)

example : Stateless.Equal bls_iso_map_g2.requirements :=
  Crypto.BlsIsoMapG2.X86_64.Ambient.bls_iso_map_g2.equal

example : Stateless.Equal ADX.Ambient.bls_iso_map_g2.requirements :=
  Crypto.BlsIsoMapG2.X86_64.ADX.Ambient.bls_iso_map_g2.equal

variable [FeatureProfile]

example {base : Val} (c : Call base) :
    Region.Disjoint ⟨c.cpu.regs.get .rdi, 192⟩ ⟨c.cpu.regs.get .rsi, 288⟩ ∧
    frame c.cpu = ⟨c.cpu.regs.get .rsp - 1704#64, 1704⟩ ∧ specification.stepBound c = instructionBound :=
  ⟨c.inputOutput false, rfl, rfl⟩

example {base : Val} (c : Call base) (t : Cpu) (r : specification.result c t) :
    t.regs.get .rax = 0 ∧ tripleAt (byteView t.mem) (c.cpu.regs.get .rsi) =
      mapped (byteView c.cpu.mem) (c.cpu.regs.get .rdi) ∧
    t.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    t.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    (∀ i : Fin 6, t.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧
    t.ms = none ∧ platformState t = platformState c.cpu :=
  by
    have h := r.value
    change (read (layout c.cpu) t.mem (.work 5), read (layout c.cpu) t.mem (.work 6),
      read (layout c.cpu) t.mem (.work 7)) =
      referenceValue (read (layout c.cpu) c.cpu.mem (.input .x))
        (read (layout c.cpu) c.cpu.mem (.input .y)) at h
    simp only [← read_value] at h
    rw [outputAddress, inputAddress] at h
    exact ⟨r.status, h, r.returns, r.stack, r.saved, r.live, r.platform⟩

example {base : Val} (c : Call base) (env : c.Environment)
    (events : List Event) (out : Cpu) (path : specification.scheduled c env events out) :
    ScheduledPath c.cpu c.authority env 0 c.cpu events out ∧
    ∃ serialOut, Path c.cpu c.authority c.cpu events serialOut ∧
      ∀ p, ¬(scope c.cpu).exclusive p → serialOut.mem.read p = c.cpu.mem.read p :=
  path

end X86_64.Ambient

end Crypto.BlsIsoMapG2
