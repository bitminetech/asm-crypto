import Proofs.KzgFrCanonicalEqual

open Crypto.Baseline
open Crypto.Kzg.FrSub (ScalarBytes modulus)
open Crypto.Kzg.FrInverse (decode)
open EthLib.Base.ByteOrder (ofLE toLE)
open EthLib.Cryptography.Bls (Fr)

namespace Crypto.Kzg.FrCanonical

example (a : ScalarBytes) :
    referenceBytes a = toLE 32 (Fr.val (decode a)) ∧ ofLE (referenceBytes a) < modulus :=
  ⟨rfl, reference_bounded a⟩

example (a : ScalarBytes) :
    referenceBytes a = toLE 32 (ofLE a *
      0x1bbe869330009d577204078a4f77266aab6fca8f09dc705f13f75b69fe75c040 % modulus) := by
  rw [← multiply_one]
  simp [FrMul.referenceBytes, FrMul.referenceValue, EthLib.Base.ByteOrder.ofLE_toLE, FrMul.radixInverse]

-- The registered calls use the original CPU and authority. Their invocation
-- contracts specify permissions on the call regions.
namespace ARM64

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

example : Stateless.Equal kzg_fr_canonical.requirements := kzg_fr_canonical.equal

example {base} (c : Invocation base) :
    inputRegion c.cpu = ⟨c.cpu.readReg64 .x0, 32⟩ ∧
    outputRegion c.cpu = ⟨c.cpu.readReg64 .x1, 32⟩ ∧
    (outputRegion c.cpu).Disjoint (inputRegion c.cpu) ∧
    stackRegion c.cpu = ⟨c.cpu.sp - 128, 128⟩ :=
  ⟨rfl, rfl, c.outputInput, rfl⟩

example {base} (c : Invocation base) (env : c.Environment) events out cost
    (profile : InstructionObservation → Nat)
    (run : specification.costed c env profile events out cost) :
    LinkedSchedule (imageAt base) env 0 c.cpu events out ∧ cost = (events.map profile).sum := run

example {base} (c : Invocation base) (env : c.Environment) events out
    (run : specification.scheduled c env events out) :
    LinkedSchedule (imageAt base) env 0 c.cpu events out := run

example {base} (c : Invocation base) (out : Arm64.State) (r : Result c out) :
    out.readReg64 .x0 = 0 ∧ out.pc = c.cpu.readReg64 .lr ∧ out.status = .Running ∧
    ModeledCPUABI c.cpu out ∧
    encode (readLimbs out.mem (c.cpu.readReg64 .x1)) =
      toLE 32 (Fr.val (decode (encode (readLimbs c.cpu.mem (c.cpu.readReg64 .x0))))) ∧
    ofLE (encode (readLimbs out.mem (c.cpu.readReg64 .x1))) < modulus ∧
    (∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →
      out.mem.cells p = c.cpu.mem.cells p) :=
  ⟨r.returnStatus, r.returns, r.running, r.abi, r.bytes, r.bytes ▸ reference_bounded _, r.frame⟩

example {base} (c : Invocation base) (env : c.Environment) (fpcr : BitVec 32) :
    ∃ out events, FramedSchedule (imageAt base) env modelStep (modelEnvironment env) 0
        ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩ ∧ events.length ≤ 241 ∧ Result c out :=
  referenceWithFPCR c env fpcr

end ARM64

namespace X86_64

open X86
open Crypto.X86_64 (platformState savedReg Event)
open Crypto.P256.ModAdd.X86_64 (readLimbs)

example : Stateless.Equal kzg_fr_canonical.requirements := kzg_fr_canonical.equal

example {base} (c : Invocation base) :
    inputRegion c.cpu = ⟨c.cpu.regs.get .rdi, 32⟩ ∧
    outputRegion c.cpu = ⟨c.cpu.regs.get .rsi, 32⟩ ∧
    (outputRegion c.cpu).Disjoint (inputRegion c.cpu) ∧
    ownedStack c.cpu = ⟨c.cpu.regs.get .rsp - 136, 136⟩ ∧
    linkageRegion c.cpu = ⟨c.cpu.regs.get .rsp, 8⟩ :=
  ⟨rfl, rfl, c.outputInput, rfl, rfl⟩

example {base} (c : Invocation base) (env : c.Environment) events out cost
    (profile : Event → Nat) (run : specification.costed c env profile events out cost) :
    LinkedSchedule base c.authority env 0 c.cpu events out ∧
      cost = (events.map profile).sum := run

example {base} (c : Invocation base) (env : c.Environment) events out
    (run : specification.scheduled c env events out) :
    LinkedSchedule base c.authority env 0 c.cpu events out := run

example {base} (c : Invocation base) (out : Cpu) (r : Result c out) :
    out.regs.get .rax = 0 ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8 ∧ out.ms = none ∧
    (∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧
    platformState out = platformState c.cpu ∧
    encode (readLimbs out.mem (c.cpu.regs.get .rsi)) =
      toLE 32 (Fr.val (decode (encode (readLimbs c.cpu.mem (c.cpu.regs.get .rdi))))) ∧
    ofLE (encode (readLimbs out.mem (c.cpu.regs.get .rsi))) < modulus ∧
    (∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →
      out.mem.read p = c.cpu.mem.read p) :=
  ⟨r.returnStatus, r.pc, r.stack, r.live, r.saved, r.platform, r.bytes, r.bytes ▸ reference_bounded _, r.frame⟩

end X86_64

namespace RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (Op)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

example : Stateless.Equal kzg_fr_canonical.requirements := kzg_fr_canonical.equal

example {base} (c : Invocation base) :
    inputRegion c.cpu = ⟨c.cpu.reg 10, 32⟩ ∧ outputRegion c.cpu = ⟨c.cpu.reg 11, 32⟩ ∧
    (outputRegion c.cpu).Disjoint (inputRegion c.cpu) ∧
    stackRegion c.cpu = ⟨c.cpu.reg 2 - 224, 224⟩ :=
  ⟨rfl, rfl, c.outputInput, rfl⟩

example {base} (c : Invocation base) (i : Image) (j : Fin 2) :
    c.cpu.mem.read8 (i.address base + BitVec.ofNat 64 (byteLength i.bytes + j.val)) =
      (#[0x01, 0x00] : Array UInt8)[j.val]!.toBitVec := by
  cases i <;> exact c.fetchSuffix _ j

example {base} (c : Invocation base) (env : c.Environment)
    (events : List (List Access)) (out : EndState) cost (profile : List Access → Nat)
    (run : specification.costed c env profile events out cost) :
    (OpSchedule polyInstruction Op.width Op.step Op.accesses env.schedule 0 env.machine
      c.cpu events out.2 out.1 ∧ StateAgrees out.2 out.1 ∧
        SystemRegistersAgree env.machine out.2) ∧ cost = (events.map profile).sum := run

example {base} (c : Invocation base) (env : c.Environment)
    (events : List (List Access)) (out : EndState) (run : specification.scheduled c env events out) :
    OpSchedule polyInstruction Op.width Op.step Op.accesses env.schedule 0 env.machine
      c.cpu events out.2 out.1 ∧ StateAgrees out.2 out.1 ∧
        SystemRegistersAgree env.machine out.2 := run

example {base} (c : Invocation base) (out : CPU) (r : Result c out) :
    out.reg 10 = 0 ∧ out.pc = c.cpu.reg 1 ∧ out.reg 2 = c.cpu.reg 2 ∧
    (∀ i : Fin 13, out.reg (savedReg i) = c.cpu.reg (savedReg i)) ∧
    (∀ reg ∈ ([3, 4] : List Crypto.RISCV64.Reg), out.reg reg = c.cpu.reg reg) ∧
    encode (readLimbs out.mem (c.cpu.reg 11)) =
      toLE 32 (Fr.val (decode (encode (readLimbs c.cpu.mem (c.cpu.reg 10))))) ∧
    ofLE (encode (readLimbs out.mem (c.cpu.reg 11))) < modulus ∧
    (∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p) :=
  ⟨r.returnStatus, r.pc, r.sp, r.calleeSaved, r.fixed, r.bytes, r.bytes ▸ reference_bounded _, r.frame⟩

end RISCV64
end Crypto.Kzg.FrCanonical
