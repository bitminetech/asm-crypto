import Proofs.KzgFrPow

open Crypto.Baseline
open Crypto.Kzg.FrSub (ScalarBytes modulus)
open Crypto.Kzg.FrInverse (decode)
open EthLib.Base.ByteOrder (ofLE)
open EthLib.Cryptography.Bls (Fr)

namespace Crypto.Kzg.FrPow

def Contract (base exponent : ScalarBytes) (status : BitVec 64) (out : ScalarBytes) : Prop :=
  status = 0 ∧ ofLE out < modulus ∧ decode out = Fr.powNat (decode base) (ofLE exponent)

theorem contract_of_reference {base exponent out : ScalarBytes} {status : BitVec 64}
    (success : status = 0) (value : out = referenceBytes base exponent) :
    Contract base exponent status out :=
  ⟨success, value.symm ▸ reference_canonical base exponent, value.symm ▸ reference_decoded base exponent⟩

namespace ARM64

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.ARM64.CallFrame (State)

example : Stateless.Equal kzg_fr_pow.requirements := kzg_fr_pow.equal

example {base} (c : Invocation base) :
    baseRegion c.cpu = ⟨c.cpu.readReg64 .x0, 32⟩ ∧
    exponentRegion c.cpu = ⟨c.cpu.readReg64 .x1, 32⟩ ∧
    resultRegion c.cpu = ⟨c.cpu.readReg64 .x2, 32⟩ ∧
    scratchRegion c.cpu = ⟨c.cpu.sp - 192, 192⟩ :=
  ⟨rfl, rfl, rfl, rfl⟩

example {base} (c : Invocation base) (out : Arm64.State) (r : Result c out) :
    out.pc = c.cpu.readReg64 .lr ∧ out.status = .Running ∧ ModeledCPUABI c.cpu out ∧
      Contract (inputBytes c.cpu) (exponentBytes c.cpu) (out.readReg64 .x0) (resultBytes c.cpu out) ∧
    (∀ p, (scope base c.cpu).protected p → ¬(scratchRegion c.cpu).Contains p →
      ¬(resultRegion c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p) :=
  ⟨r.returnAddress, r.running, r.abi, contract_of_reference r.success r.equivalent, r.frame⟩

example {base} (c : Invocation base) (env : c.Environment) events out cost
    (profile : InstructionObservation → Nat)
    (run : specification.costed c env profile events out cost) :
    LinkedSchedule (imageAt base) env 0 c.cpu events out ∧ cost = (events.map profile).sum := run

example {base} (c : Invocation base) (env : c.Environment) (fpcr : BitVec 32) :
    ∃ out events, FramedSchedule (imageAt base) env modelStep (modelEnvironment env) 0
      ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩ ∧ events.length ≤ stepBound ∧ Result c out :=
  referenceWithFPCR c env fpcr

end ARM64

namespace X86_64

open X86
open Crypto.X86_64 (savedReg)

example : Stateless.Equal kzg_fr_pow.requirements := kzg_fr_pow.equal

example {base} (c : Invocation base) :
    inputArea c.cpu = ⟨c.cpu.regs.get .rdi, 32⟩ ∧
    exponentInput c.cpu = ⟨c.cpu.regs.get .rsi, 32⟩ ∧
    outputArea c.cpu = ⟨c.cpu.regs.get .rdx, 32⟩ ∧
    totalStack c.cpu = ⟨c.cpu.regs.get .rsp - 200, 200⟩ ∧
    linkedReturn c.cpu = ⟨c.cpu.regs.get .rsp, 8⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

example {base} (c : Invocation base) (out : Cpu) (r : Result c out) :
    out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8 ∧ out.ms = none ∧
    (∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧
    abiPlatform out = abiPlatform c.cpu ∧
    Contract (inputBytes c.cpu) (exponentBytes c.cpu) (out.regs.get .rax) (outputBytes c.cpu out) ∧
    (∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →
      out.mem.read p = c.cpu.mem.read p) :=
  ⟨r.pc, r.stack, r.live, r.saved, r.platform, contract_of_reference r.status r.value, r.frame⟩

example {base} (c : Invocation base) (env : c.Environment) events out cost
    (run : specification.costed c env () events out cost) :
    LinkedSchedule base c.authority env 0 c.cpu events out ∧ cost = events.length := run

end X86_64

namespace RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (PlacedSailTransfer)

example : Stateless.Equal kzg_fr_pow.requirements := kzg_fr_pow.equal

example {base} (c : Invocation base) :
    sourceArea c.cpu = ⟨c.cpu.reg 10, 32⟩ ∧
    exponentInput c.cpu = ⟨c.cpu.reg 11, 32⟩ ∧
    resultArea c.cpu = ⟨c.cpu.reg 12, 32⟩ ∧
    totalStack c.cpu = ⟨c.cpu.reg 2 - 288, 288⟩ :=
  ⟨rfl, rfl, rfl, rfl⟩

example {base} (c : Invocation base) (out : CPU) (r : Result c out) :
    out.pc = c.cpu.reg 1 ∧ out.reg 2 = c.cpu.reg 2 ∧
    out.reg 3 = c.cpu.reg 3 ∧ out.reg 4 = c.cpu.reg 4 ∧
    (∀ i : Fin 13, out.reg (saved[i.val]?.getD 0) = c.cpu.reg (saved[i.val]?.getD 0)) ∧
    Contract (inputBytes c.cpu) (exponentBytes c.cpu) (out.reg 10) (outputBytes c.cpu out) ∧
    (∀ p, (scope base c.cpu).protected p → ¬(totalStack c.cpu).Contains p →
      ¬(resultArea c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p) :=
  ⟨r.pc, r.stack, r.globalPointer, r.threadPointer, r.saved, contract_of_reference r.status r.output, r.frame⟩

example {base} (c : Invocation base) (env : SailEnvironment c) (events : List (List Access))
    (out : CPU × Machine) (run : sailTransfer.specification.scheduled c env events out) :
    SailRun env.legacy.schedule 0 env.machine c.cpu events out.2 out.1 ∧
      StateAgrees out.2 out.1 ∧ SystemRegistersAgree env.machine out.2 :=
  run.2

example {base} (c : Invocation base) (env : SailEnvironment c) (events : List (List Access))
    (out : CPU × Machine) (profile : List Access → Nat) (cost : Nat)
    (run : sailTransfer.specification.costed c env profile events out cost) :
    (SailRun env.legacy.schedule 0 env.machine c.cpu events out.2 out.1 ∧
      StateAgrees out.2 out.1 ∧ SystemRegistersAgree env.machine out.2) ∧
      cost = (events.map profile).sum :=
  ⟨run.2, run.1.2⟩

end RISCV64
end Crypto.Kzg.FrPow
