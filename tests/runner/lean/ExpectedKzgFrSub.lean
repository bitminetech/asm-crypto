import Proofs.KzgFrSub

open Crypto.Baseline
open EthLib.Base.ByteOrder (ofLE toLE)
open EthLib.Cryptography.Bls (Fr)

namespace Crypto.Kzg.FrSub

example (a b : ScalarBytes) (hb : ofLE b < modulus) :
    referenceBytes a b = toLE 32 (Fr.ofNat (ofLE a) - Fr.ofNat (ofLE b)).val :=
  reference_bytes a b hb

example (a b : Crypto.Kzg.FrSub.ScalarBytes) :
    reference a b < Crypto.Kzg.FrSub.modulus :=
  reference_canonical a b

example (a b : Crypto.Kzg.FrSub.ScalarBytes)
    (hb : ofLE b < Crypto.Kzg.FrSub.modulus) :
    Crypto.Kzg.FrInverse.decode (referenceBytes a b) =
      (Crypto.Kzg.FrInverse.decode a - Crypto.Kzg.FrInverse.decode b : Fr) :=
  decode_reference a b hb

example : Crypto.Kzg.FrInverse.radix * Crypto.Kzg.FrMul.radixInverse % Crypto.Kzg.FrSub.modulus = 1 :=
  Crypto.Kzg.FrInverse.radix_inverse

open Crypto.Kzg

namespace ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (ScheduledExecution)
open Crypto.KzgFrNeg.ARM64 (FramedExecution modelStep modelEnvironment)

example : Stateless.Equal kzg_fr_sub.requirements := kzg_fr_sub.equal

example {base} (c : Invocation base) :
    leftRegion c.cpu = ⟨c.cpu.readReg64 .x0, 32⟩ ∧ rightRegion c.cpu = ⟨c.cpu.readReg64 .x1, 32⟩ ∧
    resultRegion c.cpu = ⟨c.cpu.readReg64 .x2, 32⟩ ∧ specification.stepBound c = 24 :=
  ⟨rfl, rfl, rfl, rfl⟩

example {base} (c : Invocation base) (env : c.Environment) events out cost
    (profile : InstructionObservation → Nat)
    (run : specification.costed c env profile events out cost) :
    ScheduledExecution (program base) env 0 c.cpu events out ∧ cost = (events.map profile).sum := run

example {base} (c : Invocation base) (out : Arm64.State) (r : specification.result c out) :
    out.readReg64 .x0 = 0 ∧ out.pc = c.cpu.readReg64 .lr ∧ out.status = .Running ∧
    ModeledCPUABI c.cpu out ∧
    FrInverse.decode (encodeLimbs (Crypto.P256.ModAdd.ARM64.readLimbs out.mem (c.cpu.readReg64 .x2))) =
      FrInverse.decode (encodeLimbs (Crypto.P256.ModAdd.ARM64.readLimbs c.cpu.mem (c.cpu.readReg64 .x0))) -
        FrInverse.decode (encodeLimbs (Crypto.P256.ModAdd.ARM64.readLimbs c.cpu.mem (c.cpu.readReg64 .x1))) ∧
    encodeLimbs (Crypto.P256.ModAdd.ARM64.readLimbs out.mem (c.cpu.readReg64 .x2)) = resultOf c ∧
    (∀ p, (scopeAt base c.cpu).protected p → ¬(resultRegion c.cpu).Contains p →
      out.mem.cells p = c.cpu.mem.cells p) :=
  ⟨r.status, r.returns, r.live, r.abi, r.decoded, r.bytes, r.frame⟩

example {base} (c : Invocation base) (env : c.Environment) (fpcr : BitVec 32) :
    ∃ out events, FramedExecution (program base) env modelStep (modelEnvironment env) 0
        ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩ ∧ events.length ≤ 24 ∧ Result c out :=
  referenceWithFPCR c env fpcr

end ARM64

namespace X86_64

open X86
open Crypto.X86_64 (platformState savedReg Event)
open Crypto.P256.ModAdd.X86_64 (readLimbs ScheduledExecution)

example : Stateless.Equal kzg_fr_sub.requirements := kzg_fr_sub.equal

example {base} (c : Invocation base) :
    fieldRegion (inputAddr c.cpu) = ⟨c.cpu.regs.get .rdi, 32⟩ ∧
    fieldRegion (rightAddr c.cpu) = ⟨c.cpu.regs.get .rsi, 32⟩ ∧
    fieldRegion (resultAddr c.cpu) = ⟨c.cpu.regs.get .rdx, 32⟩ ∧
    stackRegion c.cpu = ⟨c.cpu.regs.get .rsp, 8⟩ ∧ specification.stepBound c = 26 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

example {base} (c : Invocation base) (env : c.Environment) events out cost
    (profile : Event → Nat) (run : specification.costed c env profile events out cost) :
    ScheduledExecution x86Instructions base c.authority env 0 c.cpu events out ∧
      cost = (events.map profile).sum := run

example {base} (c : Invocation base) (out : Cpu) (r : specification.result c out) :
    out.regs.get .rax = 0 ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8 ∧ out.ms = none ∧
    (∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧
    platformState out = platformState c.cpu ∧
    FrInverse.decode (toLE 32 (readLimbs out.mem (resultAddr c.cpu)).value) =
      FrInverse.decode (toLE 32 (left c.cpu).value) - FrInverse.decode (toLE 32 (right c.cpu).value) ∧
    toLE 32 (readLimbs out.mem (resultAddr c.cpu)).value =
      toLE 32 (Fr.ofNat (ofLE (toLE 32 (left c.cpu).value)) -
        Fr.ofNat (ofLE (toLE 32 (right c.cpu).value))).val ∧
    (∀ p, (callScope base c.cpu).protected p → ¬(fieldRegion (resultAddr c.cpu)).Contains p →
      out.mem.read p = c.cpu.mem.read p) :=
  ⟨r.status, r.returns, r.stack, r.live, r.regs, r.platform, r.decoded, r.fieldValue, r.unchanged⟩

end X86_64

namespace RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64.SailPort (Machine StateAgrees SystemRegistersAgree)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.ModAdd.RISCV64.Linked (Scheduled SailRun)

example : Stateless.Equal kzg_fr_sub.requirements := kzg_fr_sub.equal

example {base} (c : Invocation base) :
    leftRegion c.cpu = ⟨c.cpu.reg 10#5, 32⟩ ∧ rightRegion c.cpu = ⟨c.cpu.reg 11#5, 32⟩ ∧
    resultRegion c.cpu = ⟨c.cpu.reg 12#5, 32⟩ ∧ riscvFetchSuffix = [0x13, 0x00] :=
  ⟨rfl, rfl, rfl, rfl⟩

example {base} (c : Invocation base) (env : SailEnvironment c)
    (events : List (List Access)) (out : CPU) (final : Machine)
    (run : sailTransfer.specification.scheduled c env events (out, final)) :
    Scheduled riscvInstructions base env.legacy.schedule 0 c.cpu events out ∧
    SailRun env.legacy.schedule 0 env.machine c.cpu events final out ∧
    StateAgrees final out ∧ SystemRegistersAgree env.machine final := run

example {base} (c : Invocation base) (out : CPU) (r : specification.result c out) :
    out.reg 10#5 = 0 ∧ out.pc = c.cpu.reg 1#5 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧
    FrInverse.decode (toLE 32 (readLimbs out.mem (c.cpu.reg 12#5)).value) =
      FrInverse.decode (toLE 32 (readLimbs c.cpu.mem (c.cpu.reg 10#5)).value) -
        FrInverse.decode (toLE 32 (readLimbs c.cpu.mem (c.cpu.reg 11#5)).value) ∧
    toLE 32 (readLimbs out.mem (c.cpu.reg 12#5)).value = expected c.cpu ∧
    (∀ p, (scopeAt base c.cpu).protected p → ¬(resultRegion c.cpu).Contains p →
      out.mem.cells p = c.cpu.mem.cells p) :=
  ⟨r.status, r.returns, r.saved _ (by decide), r.decoded, r.bytes, r.frame⟩

example {base} (c : Invocation base) (out : CPU) (r : specification.result c out) (i : Fin 2) :
    out.mem.read8 (base + BitVec.ofNat 64 (byteLength riscvInstructions + i.val)) =
      riscvFetchSuffix[i.val]!.toBitVec := r.returnSuffix i

end RISCV64
end Crypto.Kzg.FrSub
