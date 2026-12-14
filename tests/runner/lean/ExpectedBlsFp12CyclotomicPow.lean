import Proofs.BlsFp12CyclotomicPowEqual

open Crypto.Baseline
open Crypto.BlsFp12Mul (fromFp12 toFp12 element values)
open EthLib.Cryptography.Bls (Fp12)

namespace Crypto.BlsFp12CyclotomicPow

private def powerAtInput (m : Arm64.Memory) (p e : BitVec 64) :=
  fromFp12 (toFp12 (element m p) ^ e.toNat)

namespace ARM64.Ambient

open Crypto.ARM64.Imported
open Crypto.BlsFp2MulNrStandard.ARM64 (framedStep framedAmbient)

example : Stateless.Equal bls_fp12_cyclotomic_pow.requirements :=
  Crypto.BlsFp12CyclotomicPow.ARM64.Ambient.bls_fp12_cyclotomic_pow.equal

example {base : BitVec 64} (c : Call base) :
    Region.Disjoint ⟨c.cpu.readReg64 .x2, 576⟩ ⟨c.cpu.readReg64 .x0, 576⟩ ∧
    Region.Disjoint ⟨c.cpu.readReg64 .x2, 576⟩ ⟨c.cpu.readReg64 .x1, 8⟩ ∧
    ((toFp12 (element c.cpu.mem (c.cpu.readReg64 .x0))) = 0 ∨ BlsFp12CyclotomicSquare.InSubgroup (toFp12 (element c.cpu.mem (c.cpu.readReg64 .x0)))) ∧
    stack c.cpu = ⟨c.cpu.sp - 3664#64, 3664⟩ ∧ specification.stepBound c = stepBound :=
  ⟨c.resultBase,c.resultExponent,c.subgroup,rfl,rfl⟩

example {base : BitVec 64} (c : Call base) (t : Arm64.State) (r : specification.result c t) :
    t.readReg64 .x0 = 0 ∧
    values t.mem (c.cpu.readReg64 .x2) = powerAtInput c.cpu.mem (c.cpu.readReg64 .x0) (c.cpu.mem.read64 (c.cpu.readReg64 .x1)) ∧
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

example : Stateless.Equal bls_fp12_cyclotomic_pow.requirements :=
  Crypto.BlsFp12CyclotomicPow.RISCV64.Ambient.bls_fp12_cyclotomic_pow.equal

example {base : BitVec 64} (c : Call base) :
    Region.Disjoint ⟨c.cpu.reg 12, 576⟩ ⟨c.cpu.reg 10, 576⟩ ∧
    Region.Disjoint ⟨c.cpu.reg 12, 576⟩ ⟨c.cpu.reg 11, 8⟩ ∧
    ((toFp12 (element c.cpu.mem (c.cpu.reg 10))) = 0 ∨ BlsFp12CyclotomicSquare.InSubgroup (toFp12 (element c.cpu.mem (c.cpu.reg 10)))) ∧
    stack c.cpu = ⟨c.cpu.reg 2 - 3728#64, 3728⟩ ∧ specification.stepBound c = traceBound :=
  ⟨c.resultBase,c.resultExponent,c.subgroup,rfl,rfl⟩

example {base : BitVec 64} (c : Call base) (t : CPU) (r : specification.result c t) :
    t.reg 10 = 0 ∧ values t.mem (c.cpu.reg 12) = powerAtInput c.cpu.mem (c.cpu.reg 10) (c.cpu.mem.read64 (c.cpu.reg 11)) ∧
    t.pc = c.cpu.reg 1 ∧ t.reg 2 = c.cpu.reg 2 ∧ (∀ i : Fin 13,
      t.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register) ∧
    t.reg 3 = c.cpu.reg 3 ∧ t.reg 4 = c.cpu.reg 4 :=
  ⟨r.status, r.value, r.pc, r.sp, r.saved, r.platform.1,r.platform.2⟩

example {base : BitVec 64} (c : Call base) (env : c.Environment)
    (events : List (List Crypto.RISCV64.Access)) (out : CPU) (path : specification.scheduled c env events out) :
    (∃ final, SailPath c.cpu env.schedule 0 env.machine c.cpu events final out ∧
      StateAgrees final out ∧ SystemRegistersAgree env.machine final) ∧
    ∃ serial, Path c.cpu c.cpu events serial ∧
      ∀ p, ¬(parameters c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p :=
  path

end RISCV64.Ambient

namespace X86_64.Ambient

open X86
open Crypto.X86_64 (Event byteView savedReg platformState)

example : Stateless.Equal bls_fp12_cyclotomic_pow.requirements :=
  Crypto.BlsFp12CyclotomicPow.X86_64.Ambient.bls_fp12_cyclotomic_pow.equal

example : Stateless.Equal ADX.Ambient.bls_fp12_cyclotomic_pow.requirements :=
  Crypto.BlsFp12CyclotomicPow.X86_64.ADX.Ambient.bls_fp12_cyclotomic_pow.equal

variable [FeatureProfile]

example {base : Val} (c : Call base) :
    Region.Disjoint ⟨c.cpu.regs.get .rdx, 576⟩ ⟨c.cpu.regs.get .rdi, 576⟩ ∧
    Region.Disjoint ⟨c.cpu.regs.get .rdx, 576⟩ ⟨c.cpu.regs.get .rsi, 8⟩ ∧
    ((toFp12 (element (byteView c.cpu.mem) (c.cpu.regs.get .rdi))) = 0 ∨ BlsFp12CyclotomicSquare.InSubgroup (toFp12 (element (byteView c.cpu.mem) (c.cpu.regs.get .rdi)))) ∧
    stack c.cpu = ⟨c.cpu.regs.get .rsp - 3560#64, 3560⟩ ∧ specification.stepBound c = traceBound :=
  ⟨c.resultBase,c.resultExponent,c.subgroup,rfl,rfl⟩

example {base : Val} (c : Call base) (t : Cpu) (r : specification.result c t) :
    t.regs.get .rax = 0 ∧ values (byteView t.mem) (c.cpu.regs.get .rdx) =
      powerAtInput (byteView c.cpu.mem) (c.cpu.regs.get .rdi) (c.cpu.mem.readSize .q (c.cpu.regs.get .rsi)) ∧
    t.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    t.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    (∀ i : Fin 6, t.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧
    t.ms = none ∧ platformState t = platformState c.cpu :=
  ⟨r.status, r.value, r.returns, r.stackPointer, r.saved, r.live, r.platform⟩

example {base : Val} (c : Call base) (env : c.Environment)
    (events : List Event) (out : Cpu) (path : specification.scheduled c env events out) :
    ScheduledPath c.cpu c.authority env 0 c.cpu events out ∧
    ∃ serial, Path c.cpu c.authority c.cpu events serial ∧
      ∀ p, ¬(parameters c.cpu).exclusive p → serial.mem.read p = c.cpu.mem.read p :=
  path

end X86_64.Ambient

end Crypto.BlsFp12CyclotomicPow
