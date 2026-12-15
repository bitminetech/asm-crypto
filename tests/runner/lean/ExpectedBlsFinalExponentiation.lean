import Proofs.BlsFinalExponentiationEqual

open Crypto.Baseline
open Crypto.BlsFp12Mul (fromFp12 toFp12 element values)
open EthLib.Cryptography.Bls (Fp12)

namespace Crypto.BlsFinalExponentiation

private def expected (m n : Arm64.Memory) (src dst work : BitVec 64) (size : Nat) (ret : BitVec 64) :=
  ret = (if 2888 ≤ size then 0#64 else 1#64) ∧
  (2888 ≤ size → values n dst =
    fromFp12 (EthLib.Cryptography.Bls.finalExponentiation (toFp12 (element m src)))) ∧
  (size < 2888 → ∀ p, (Region.mk dst 576).Contains p ∨ (Region.mk work size).Contains p →
    n.cells p = m.cells p)

namespace ARM64

open Crypto.ARM64.Imported
open Crypto.BlsFp2MulNrStandard.ARM64 (framedStep framedAmbient)

example : Stateless.Equal bls_final_exponentiation.requirements :=
  Crypto.BlsFinalExponentiation.ARM64.bls_final_exponentiation.equal

example {base : BitVec 64} (c : Invocation base) :
    Region.Disjoint ⟨(c.cpu.readReg64 .x2), 576⟩ ⟨(c.cpu.readReg64 .x0), 576⟩ ∧
    Region.Disjoint ⟨(c.cpu.readReg64 .x1), c.size⟩ ⟨(c.cpu.readReg64 .x0), 576⟩ ∧
    Region.Disjoint ⟨(c.cpu.readReg64 .x1), c.size⟩ ⟨(c.cpu.readReg64 .x2), 576⟩ ∧
    8 ≤ c.size ∧ c.cpu.mem.read64 (c.cpu.readReg64 .x1) = BitVec.ofNat 64 c.size ∧
    stack c.cpu = ⟨c.cpu.sp - 3760#64, 3760⟩ ∧ specification.stepBound c = stepBound :=
  ⟨c.valid.separate,c.valid.workInput,c.valid.workResult,c.valid.header,c.extent,rfl,rfl⟩

example {base : BitVec 64} (c : Invocation base) (t : Arm64.State) (r : specification.result c t) :
    expected c.cpu.mem t.mem (c.cpu.readReg64 .x0) (c.cpu.readReg64 .x2) (c.cpu.readReg64 .x1) c.size (t.readReg64 .x0) ∧
    t.pc = c.cpu.readReg64 .lr ∧ ModeledCPUABI c.cpu t ∧ t.status = .Running :=
  ⟨r.outcome,r.pc,r.abi,r.live⟩

example {base : BitVec 64} (c : Invocation base) (env : Environment c)
    (events : List InstructionObservation) (out : Arm64.State)
    (path : specification.scheduled c env events out) :
    Crypto.ARM64.Linked.LinkedSchedule (imageAt base) env 0 c.cpu events out ∧
    (∀ fpcr, FramedSchedule base env framedStep (framedAmbient env) 0
      ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩) ∧
    ∃ serialOut, Crypto.ARM64.Linked.LinkedExecution (imageAt base) c.cpu events serialOut ∧
      ∀ p, ¬(scope c).exclusive p → serialOut.mem.cells p = c.cpu.mem.cells p :=
  path

end ARM64

namespace RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (frameSlot)

example : Stateless.Equal bls_final_exponentiation.requirements :=
  Crypto.BlsFinalExponentiation.RISCV64.bls_final_exponentiation.equal

example {base : BitVec 64} (c : Call base) :
    Region.Disjoint ⟨(c.cpu.reg 12), 576⟩ ⟨(c.cpu.reg 10), 576⟩ ∧
    Region.Disjoint ⟨(c.cpu.reg 11), c.size⟩ ⟨(c.cpu.reg 10), 576⟩ ∧
    Region.Disjoint ⟨(c.cpu.reg 11), c.size⟩ ⟨(c.cpu.reg 12), 576⟩ ∧
    8 ≤ c.size ∧ c.cpu.mem.read64 (c.cpu.reg 11) = BitVec.ofNat 64 c.size ∧
    stack c.cpu = ⟨c.cpu.reg 2 - 3840#64, 3840⟩ ∧ specification.stepBound c = stepBound :=
  ⟨c.entry.valid.separate,c.entry.valid.workInput,c.entry.valid.workResult,c.entry.valid.header,c.entry.extent,rfl,rfl⟩

example {base : BitVec 64} (c : Call base) (t : CPU) (r : specification.result c t) :
    expected c.cpu.mem t.mem (c.cpu.reg 10) (c.cpu.reg 12) (c.cpu.reg 11) c.size (t.reg 10) ∧
    t.pc = c.cpu.reg 1 ∧ t.reg 2 = c.cpu.reg 2 ∧ (∀ i : Fin 13,
      t.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register) ∧
    t.reg 3 = c.cpu.reg 3 ∧ t.reg 4 = c.cpu.reg 4 :=
  ⟨r.outcome,r.pc,r.sp,r.saved,r.platform 3 (.inl rfl),r.platform 4 (.inr rfl)⟩

example {base : BitVec 64} (c : Call base) (env : c.Environment)
    (events : List (List Crypto.BlsFp12Frobenius.RISCV64.Observation)) (out : CPU) (path : specification.scheduled c env events out) :
    (∃ final, SailPath env.schedule 0 env.machine c.cpu events final out ∧
      StateAgrees final out ∧ SystemRegistersAgree env.machine final) ∧
    ∃ serial, FullPath c.cpu c.cpu events serial ∧
      ∀ p, ¬c.scope.exclusive p → serial.mem.cells p = c.cpu.mem.cells p :=
  path

end RISCV64

namespace X86_64.Ambient

open X86
open Crypto.X86_64 (Event byteView savedReg platformState)

example : Stateless.Equal bls_final_exponentiation.requirements :=
  Crypto.BlsFinalExponentiation.X86_64.Ambient.bls_final_exponentiation.equal

example : Stateless.Equal ADX.Ambient.bls_final_exponentiation.requirements :=
  Crypto.BlsFinalExponentiation.X86_64.ADX.Ambient.bls_final_exponentiation.equal

variable [FeatureProfile]

example {base : Val} (c : Call base) :
    Region.Disjoint ⟨(c.cpu.regs.get .rdx), 576⟩ ⟨(c.cpu.regs.get .rdi), 576⟩ ∧
    Region.Disjoint ⟨(c.cpu.regs.get .rsi), c.size⟩ ⟨(c.cpu.regs.get .rdi), 576⟩ ∧
    Region.Disjoint ⟨(c.cpu.regs.get .rsi), c.size⟩ ⟨(c.cpu.regs.get .rdx), 576⟩ ∧
    8 ≤ c.size ∧ c.cpu.mem.readSize .q (c.cpu.regs.get .rsi) = BitVec.ofNat 64 c.size ∧
    stack c.cpu = ⟨c.cpu.regs.get .rsp - 3624#64, 3624⟩ ∧ specification.stepBound c = traceBound :=
  ⟨c.valid.separate,c.valid.workInput,c.valid.workResult,c.valid.header,c.extent,rfl,rfl⟩

example {base : Val} (c : Call base) (t : Cpu) (r : specification.result c t) :
    expected (byteView c.cpu.mem) (byteView t.mem) (c.cpu.regs.get .rdi) (c.cpu.regs.get .rdx) (c.cpu.regs.get .rsi) c.size (t.regs.get .rax) ∧
    t.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    t.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    (∀ i : Fin 6, t.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧
    t.ms = none ∧ platformState t = platformState c.cpu :=
  ⟨r.outcome,r.returns,r.stack,r.saved,r.live,r.platform⟩

example {base : Val} (c : Call base) (env : c.Environment)
    (events : List Event) (out : Cpu) (path : specification.scheduled c env events out) :
    ScheduledPath c.cpu c.authority env 0 c.cpu events out ∧
    ∃ serial, Path c.cpu c.authority c.cpu events serial ∧
      ∀ p, ¬(parameters c.cpu c.size).exclusive p → serial.mem.read p = c.cpu.mem.read p :=
  path

end X86_64.Ambient

end Crypto.BlsFinalExponentiation
