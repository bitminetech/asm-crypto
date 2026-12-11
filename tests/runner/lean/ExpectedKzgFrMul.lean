import Proofs.KzgFrMul

open Crypto.Baseline
open Crypto.Kzg.FrSub (ScalarBytes modulus)
open EthLib.Base.ByteOrder (ofLE toLE)
open EthLib.Cryptography.Bls (Fr)

namespace Crypto.Kzg.FrMul

example (a b : ScalarBytes) :
    referenceBytes a b =
      toLE 32 (ofLE a * ofLE b *
        0x1bbe869330009d577204078a4f77266aab6fca8f09dc705f13f75b69fe75c040 % modulus) := rfl

example (a b : ScalarBytes) :
    FrInverse.decode (referenceBytes a b) = (FrInverse.decode a * FrInverse.decode b : Fr) :=
  decode_reference a b

example : 2 ^ 256 * radixInverse % modulus = 1 := by decide

namespace ARM64

open Crypto.ARM64.Imported
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Poly1305.ARM64 (ScheduledExecution)
open Crypto.KzgFrNeg.ARM64 (FramedExecution modelStep modelEnvironment)

example : Stateless.Equal kzg_fr_mul.requirements := kzg_fr_mul.equal

example {base} (c : Invocation base) :
    leftRegion c.cpu = ⟨c.cpu.readReg64 .x0, 32⟩ ∧
    rightRegion c.cpu = ⟨c.cpu.readReg64 .x1, 32⟩ ∧
    resultRegion c.cpu = ⟨c.cpu.readReg64 .x2, 32⟩ ∧
    (resultRegion c.cpu).Disjoint (leftRegion c.cpu) ∧
    (resultRegion c.cpu).Disjoint (rightRegion c.cpu) ∧
    (readLimbs c.cpu.mem (c.cpu.readReg64 .x1)).value < modulus :=
  ⟨rfl, rfl, rfl, c.separateLeft, c.separateRight, c.rightBound⟩

example {base} (c : Invocation base) (env : c.Environment) events out cost
    (profile : InstructionObservation → Nat)
    (run : specification.costed c env profile events out cost) :
    ScheduledExecution (program base) env 0 c.cpu events out ∧ cost = (events.map profile).sum := run

example {base} (c : Invocation base) (out : Arm64.State) (r : specification.result c out) :
    out.readReg64 .x0 = 0 ∧ out.pc = c.cpu.readReg64 .lr ∧ out.status = .Running ∧
    ModeledCPUABI c.cpu out ∧
    FrInverse.decode (encodeLimbs (readLimbs out.mem (c.cpu.readReg64 .x2))) =
      FrInverse.decode (encodeLimbs (readLimbs c.cpu.mem (c.cpu.readReg64 .x0))) *
        FrInverse.decode (encodeLimbs (readLimbs c.cpu.mem (c.cpu.readReg64 .x1))) ∧
    encodeLimbs (readLimbs out.mem (c.cpu.readReg64 .x2)) =
      referenceBytes (encodeLimbs (readLimbs c.cpu.mem (c.cpu.readReg64 .x0)))
        (encodeLimbs (readLimbs c.cpu.mem (c.cpu.readReg64 .x1))) ∧
    (∀ p, (scopeAt base c.cpu).protected p → ¬(resultRegion c.cpu).Contains p →
      out.mem.cells p = c.cpu.mem.cells p) :=
  ⟨r.returnStatus, r.returns, r.status, r.abi, r.decoded, r.bytes, r.frame⟩

example {base} (c : Invocation base) (env : c.Environment) (fpcr : BitVec 32) :
    ∃ out events, FramedExecution (program base) env modelStep (modelEnvironment env) 0
        ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩ ∧ events.length ≤ 219 ∧ Result c out :=
  referenceWithFPCR c env fpcr

end ARM64

namespace X86_64

open X86
open Crypto.X86_64 (platformState savedReg Event)
open Crypto.P256.ModAdd.X86_64 (readLimbs)

example : Stateless.Equal kzg_fr_mul.requirements := kzg_fr_mul.equal

example {base} (c : Invocation base) :
    leftRegion c.cpu = ⟨c.cpu.regs.get .rdi, 32⟩ ∧
    rightRegion c.cpu = ⟨c.cpu.regs.get .rsi, 32⟩ ∧
    resultRegion c.cpu = ⟨c.cpu.regs.get .rdx, 32⟩ ∧
    scratchRegion c.cpu = ⟨c.cpu.regs.get .rsp - 40, 40⟩ ∧
    linkRegion c.cpu = ⟨c.cpu.regs.get .rsp, 8⟩ := ⟨rfl, rfl, rfl, rfl, rfl⟩

example {base} (c : Invocation base) (env : c.Environment) events out cost
    (profile : Event → Nat) (run : specification.costed c env profile events out cost) :
    ScheduledExecution base c.authority env 0 c.cpu events out ∧
      cost = (events.map profile).sum := run

example {base} (c : Invocation base) (out : Cpu) (r : specification.result c out) :
    out.regs.get .rax = 0 ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8 ∧ out.ms = none ∧
    (∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧
    platformState out = platformState c.cpu ∧
    FrInverse.decode (encoded (readLimbs out.mem (c.cpu.regs.get .rdx))) =
      FrInverse.decode (encoded (readLimbs c.cpu.mem (c.cpu.regs.get .rdi))) *
        FrInverse.decode (encoded (readLimbs c.cpu.mem (c.cpu.regs.get .rsi))) ∧
    encoded (readLimbs out.mem (c.cpu.regs.get .rdx)) =
      referenceBytes (encoded (readLimbs c.cpu.mem (c.cpu.regs.get .rdi)))
        (encoded (readLimbs c.cpu.mem (c.cpu.regs.get .rsi))) ∧
    (∀ p, (callScope base c.cpu).protected p → ¬(resultRegion c.cpu).Contains p →
      ¬(scratchRegion c.cpu).Contains p → out.mem.read p = c.cpu.mem.read p) :=
  ⟨r.status, r.pc, r.stack, r.live, r.callee, r.platform, r.decoded, r.result, r.frame⟩

end X86_64

namespace RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (Op ScheduledExecution)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

example : Stateless.Equal kzg_fr_mul.requirements := kzg_fr_mul.equal

example {base} (c : Invocation base) :
    leftRegion c.cpu = ⟨c.cpu.reg 10, 32⟩ ∧ rightRegion c.cpu = ⟨c.cpu.reg 11, 32⟩ ∧
    resultRegion c.cpu = ⟨c.cpu.reg 12, 32⟩ ∧ riscvFetchSuffix = #[0x01, 0x00] :=
  ⟨rfl, rfl, rfl, rfl⟩

example {base} (c : Invocation base) (env : c.Environment) events out cost
    (profile : List Access → Nat) (run : specification.costed c env profile events out cost) :
    ScheduledExecution riscvInstructions base env.schedule 0 c.cpu program events out ∧
      cost = (events.map profile).sum := run

example {base} (c : Invocation base) (env : SailEnvironment c)
    (events : List (List Access)) (out : CPU) (final : Machine)
    (run : sailTransfer.specification.scheduled c env events (out, final)) :
    ScheduledExecution riscvInstructions base env.legacy.schedule 0 c.cpu program events out ∧
    OpSchedule polyInstruction Op.width Op.step Op.accesses env.legacy.schedule 0 env.machine
      c.cpu events final out ∧ StateAgrees final out ∧ SystemRegistersAgree env.machine final := run

example {base} (c : Invocation base) (out : CPU) (r : specification.result c out) :
    out.reg 10 = 0 ∧ out.pc = c.cpu.reg 1 ∧ out.reg 1 = c.cpu.reg 1 ∧ out.reg 2 = c.cpu.reg 2 ∧
    (∀ reg ∈ stableRegisters ++ saveRegs, out.reg reg = c.cpu.reg reg) ∧
    FrInverse.decode (encoded (readLimbs out.mem (c.cpu.reg 12))) =
      FrInverse.decode (encoded (readLimbs c.cpu.mem (c.cpu.reg 10))) *
        FrInverse.decode (encoded (readLimbs c.cpu.mem (c.cpu.reg 11))) ∧
    encoded (readLimbs out.mem (c.cpu.reg 12)) =
      referenceBytes (encoded (readLimbs c.cpu.mem (c.cpu.reg 10)))
        (encoded (readLimbs c.cpu.mem (c.cpu.reg 11))) ∧
    (∀ p, (scope base c.cpu).protected p → ¬(stackRegion c.cpu).Contains p →
      ¬(resultRegion c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p) :=
  ⟨r.status, r.pc, r.link, r.stack, r.saved, r.decoded, r.output, r.frame⟩

example {base} (c : Invocation base) (out : CPU) (r : specification.result c out) (i : Fin 2) :
    out.mem.read8 (base + BitVec.ofNat 64 (byteLength riscvInstructions + i.val)) =
      riscvFetchSuffix[i.val]!.toBitVec := r.returnSuffix i

end RISCV64
end Crypto.Kzg.FrMul
