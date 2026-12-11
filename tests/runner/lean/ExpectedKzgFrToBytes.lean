import Proofs.KzgFrToBytes

open Crypto.Baseline
open Crypto.Kzg.FrSub (ScalarBytes)
open Crypto.P256.ModAdd (Words)
open Crypto.Kzg.FrInverse (decode)
open EthLib.Base.ByteOrder (toLE)
open EthLib.Cryptography.Bls (Fr)

namespace Crypto.Kzg.FrToBytes

example (a : ScalarBytes) :
    (referenceBytes a).toList = (Fr.toBytesBE (decode a)).data.toList :=
  reference_layout a

example (a : ScalarBytes) :
    (Crypto.Kzg.FrCanonical.referenceBytes a).reverse = referenceBytes a :=
  canonical_bytes a

private def encode (w : Words) : ScalarBytes := toLE 32 w.value

private theorem exact_encoding {input actual : ScalarBytes} (h : actual = referenceBytes input) :
    actual.toList = (Fr.toBytesBE (decode input)).data.toList :=
  (congrArg Vector.toList h).trans (reference_layout input)

-- The registered calls use the original CPU and authority. Their invocation
-- contracts specify permissions on the call regions.
namespace ARM64

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

example : Stateless.Equal kzg_fr_to_bytes.requirements := kzg_fr_to_bytes.equal

example {base} (c : Invocation base) :
    inputRegion c.cpu = ⟨c.cpu.readReg64 .x0, 32⟩ ∧
    outputRegion c.cpu = ⟨c.cpu.readReg64 .x1, 32⟩ ∧
    (outputRegion c.cpu).Disjoint (inputRegion c.cpu) ∧
    stackRegion c.cpu = ⟨c.cpu.sp - 256, 256⟩ :=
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
    (encode (readLimbs out.mem (c.cpu.readReg64 .x1))).toList =
      (Fr.toBytesBE (decode (encode (readLimbs c.cpu.mem (c.cpu.readReg64 .x0))))).data.toList ∧
    (∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →
      out.mem.cells p = c.cpu.mem.cells p) :=
  ⟨r.returnStatus, r.returns, r.running, r.abi, exact_encoding r.bytes, r.frame⟩

example {base} (c : Invocation base) (env : c.Environment) (fpcr : BitVec 32) :
    ∃ out events, FramedSchedule (imageAt base) env modelStep (modelEnvironment env) 0
        ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩ ∧ events.length ≤ 268 ∧ Result c out :=
  referenceWithFPCR c env fpcr

end ARM64

namespace X86_64

open X86
open Crypto.X86_64 (platformState savedReg Event)
open Crypto.P256.ModAdd.X86_64 (readLimbs)

example : Stateless.Equal kzg_fr_to_bytes.requirements := kzg_fr_to_bytes.equal

example {base} (c : Invocation base) :
    inputRegion c.cpu = ⟨c.cpu.regs.get .rdi, 32⟩ ∧
    outputRegion c.cpu = ⟨c.cpu.regs.get .rsi, 32⟩ ∧
    (outputRegion c.cpu).Disjoint (inputRegion c.cpu) ∧
    ownedStack c.cpu = ⟨c.cpu.regs.get .rsp - 232, 232⟩ ∧
    linkageRegion c.cpu = ⟨c.cpu.regs.get .rsp, 8⟩ :=
  ⟨rfl, rfl, c.outputInput, rfl, rfl⟩

example {base} (c : Invocation base) (env : c.Environment) events out cost
    (profile : Event → Nat) (run : specification.costed c env profile events out cost) :
    Crypto.X86_64.Linked.LinkedSchedule (family base) c.authority env 0 c.cpu events out ∧
      cost = (events.map profile).sum := run

example {base} (c : Invocation base) (env : c.Environment) events out
    (run : specification.scheduled c env events out) :
    Crypto.X86_64.Linked.LinkedSchedule (family base) c.authority env 0 c.cpu events out := run

example {base} (c : Invocation base) (out : Cpu) (r : Result c out) :
    out.regs.get .rax = 0 ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8 ∧ out.ms = none ∧
    (∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧
    platformState out = platformState c.cpu ∧
    (encode (readLimbs out.mem (c.cpu.regs.get .rsi))).toList =
      (Fr.toBytesBE (decode (encode (readLimbs c.cpu.mem (c.cpu.regs.get .rdi))))).data.toList ∧
    (∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →
      out.mem.read p = c.cpu.mem.read p) :=
  ⟨r.returnStatus, r.pc, r.stack, r.live, r.saved, r.platform, exact_encoding r.bytes, r.frame⟩

end X86_64

namespace RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Kzg.FrCanonical.RISCV64 (savedReg)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (Op)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

example : Stateless.Equal kzg_fr_to_bytes.requirements := kzg_fr_to_bytes.equal

example {base} (c : Invocation base) :
    inputRegion c.cpu = ⟨c.cpu.reg 10, 32⟩ ∧ outputRegion c.cpu = ⟨c.cpu.reg 11, 32⟩ ∧
    (outputRegion c.cpu).Disjoint (inputRegion c.cpu) ∧
    stackRegion c.cpu = ⟨c.cpu.reg 2 - 368, 368⟩ :=
  ⟨rfl, rfl, c.outputInput, rfl⟩

example {base} (c : Invocation base) (i : Image) (j : Fin 2) :
    c.cpu.mem.read8 (i.address base + BitVec.ofNat 64 (byteLength i.bytes + j.val)) =
      (match i with
      | .wrapper => (#[0x13, 0x00] : Array UInt8)
      | .child _ => #[0x01, 0x00])[j.val]!.toBitVec := by
  cases i with
  | wrapper => exact c.fetchSuffix .wrapper j
  | child r => cases r <;> exact c.fetchSuffix (.child _) j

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
    (encode (readLimbs out.mem (c.cpu.reg 11))).toList =
      (Fr.toBytesBE (decode (encode (readLimbs c.cpu.mem (c.cpu.reg 10))))).data.toList ∧
    (∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p) :=
  ⟨r.returnStatus, r.pc, r.stack, r.saved, r.fixed, exact_encoding r.bytes, r.frame⟩

end RISCV64
end Crypto.Kzg.FrToBytes
