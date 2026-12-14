import Proofs.BlsFp12FrobeniusEqual

open Crypto.Baseline
open Crypto.BlsFp12Mul (fromFp12 toFp12 element values)
open EthLib.Cryptography.Bls (Fp12)

namespace Crypto.BlsFp12Frobenius

private def frobeniusAtInput (m : Arm64.Memory) (p : BitVec 64) :=
  fromFp12 (Fp12.frobenius (toFp12 (element m p)))

namespace ARM64.Ambient

open Crypto.ARM64.Imported
open Crypto.BlsFp2MulNrStandard.ARM64 (framedStep framedAmbient)

example : Stateless.Equal bls_fp12_frobenius.requirements :=
  Crypto.BlsFp12Frobenius.ARM64.Ambient.bls_fp12_frobenius.equal

example {base : BitVec 64} (c : Call base) :
    Region.Disjoint ⟨c.cpu.readReg64 .x1, 576⟩ ⟨c.cpu.readReg64 .x0, 576⟩ ∧
    stack c.cpu = ⟨c.cpu.sp - 576#64, 576⟩ ∧ specification.stepBound c = stepsBound :=
  ⟨c.placement, rfl, rfl⟩

example {base : BitVec 64} (c : Call base) (t : Arm64.State) (r : specification.result c t) :
    t.readReg64 .x0 = 0 ∧
    values t.mem (c.cpu.readReg64 .x1) = frobeniusAtInput c.cpu.mem (c.cpu.readReg64 .x0) ∧
    t.pc = c.cpu.readReg64 .lr ∧ ModeledCPUABI c.cpu t ∧ t.status = .Running :=
  ⟨r.zero, r.value, r.returns, r.abi, r.live⟩

example {base : BitVec 64} (c : Call base) (env : Environment c)
    (events : List InstructionObservation) (out : Arm64.State)
    (path : specification.scheduled c env events out) :
    Crypto.ARM64.Linked.LinkedSchedule (imageAt base) env 0 c.cpu events out ∧
    (∀ fpcr, FramedSchedule base env framedStep (framedAmbient env) 0
      ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩) ∧
    ∃ serialOut, Crypto.ARM64.Linked.LinkedExecution (imageAt base) c.cpu events serialOut ∧
      ∀ p, ¬(parameters base c.cpu).exclusive p → serialOut.mem.cells p = c.cpu.mem.cells p :=
  path

end ARM64.Ambient

namespace RISCV64.Ambient

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (frameSlot)

example : Stateless.Equal bls_fp12_frobenius.requirements :=
  Crypto.BlsFp12Frobenius.RISCV64.Ambient.bls_fp12_frobenius.equal

example {base : BitVec 64} (c : Call base) :
    Region.Disjoint ⟨c.cpu.reg 11, 576⟩ ⟨c.cpu.reg 10, 576⟩ ∧
    stack c.cpu = ⟨c.cpu.reg 2 - 512#64, 512⟩ ∧ specification.stepBound c = traceCount :=
  ⟨c.placement, rfl, rfl⟩

example {base : BitVec 64} (c : Call base) (t : CPU) (r : specification.result c t) :
    t.reg 10 = 0 ∧ values t.mem (c.cpu.reg 11) = frobeniusAtInput c.cpu.mem (c.cpu.reg 10) ∧
    t.pc = c.cpu.reg 1 ∧ t.reg 2 = c.cpu.reg 2 ∧ (∀ i : Fin 13,
      t.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register) ∧
    t.reg 3 = c.cpu.reg 3 ∧ t.reg 4 = c.cpu.reg 4 :=
  ⟨r.status, r.value, r.pc, r.sp, r.saved, r.platform 3 (.inl rfl), r.platform 4 (.inr rfl)⟩

example {base : BitVec 64} (c : Call base) (env : c.Environment)
    (events : List (List Observation)) (out : CPU) (path : specification.scheduled c env events out) :
    (∃ final, SailPath env.schedule 0 env.machine c.cpu events final out ∧
      StateAgrees final out ∧ SystemRegistersAgree env.machine final) ∧
    ∃ serial, Path base c.cpu events serial ∧
      ∀ p, ¬(parameters base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p :=
  path

end RISCV64.Ambient

namespace X86_64.Ambient

open X86
open Crypto.X86_64 (Event byteView savedReg platformState)

example : Stateless.Equal bls_fp12_frobenius.requirements :=
  Crypto.BlsFp12Frobenius.X86_64.Ambient.bls_fp12_frobenius.equal

example : Stateless.Equal ADX.Ambient.bls_fp12_frobenius.requirements :=
  Crypto.BlsFp12Frobenius.X86_64.ADX.Ambient.bls_fp12_frobenius.equal

variable [FeatureProfile]

example {base : Val} (c : Call base) :
    Region.Disjoint ⟨c.cpu.regs.get .rsi, 576⟩ ⟨c.cpu.regs.get .rdi, 576⟩ ∧
    stack c.cpu = ⟨c.cpu.regs.get .rsp - 472#64, 472⟩ ∧ specification.stepBound c = traceCount :=
  ⟨c.placement, rfl, rfl⟩

example {base : Val} (c : Call base) (t : Cpu) (r : specification.result c t) :
    t.regs.get .rax = 0 ∧ values (byteView t.mem) (c.cpu.regs.get .rsi) =
      frobeniusAtInput (byteView c.cpu.mem) (c.cpu.regs.get .rdi) ∧
    t.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    t.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    (∀ i : Fin 6, t.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧
    t.ms = none ∧ platformState t = platformState c.cpu :=
  ⟨r.status, r.value, r.pc, r.sp, r.saved, r.live, r.platform⟩

example {base : Val} (c : Call base) (env : c.Environment)
    (events : List Event) (out : Cpu) (path : specification.scheduled c env events out) :
    ScheduledPath base c.authority env 0 c.cpu events out :=
  path

end X86_64.Ambient

end Crypto.BlsFp12Frobenius
