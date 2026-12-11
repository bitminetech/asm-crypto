import Proofs.KzgFrFromBytes

open Crypto.Baseline
open Crypto.Kzg.FrSub (ScalarBytes)
open Crypto.P256.ModAdd (Words)
open Crypto.Kzg.FrInverse (decode)
open EthLib.Base.ByteOrder (toLE)
open EthLib.Cryptography.Bls (Fr)

namespace Crypto.Kzg.FrFromBytes

open Crypto.Kzg.FrFromDigest (digestAt digestValue)
open EthLib.Base.ByteOrder (ofLE)
open Crypto.Kzg.FrSub (modulus)

private def encode (w : Words) : ScalarBytes := toLE 32 w.value

private def contract (input : ScalarBytes) (status : BitVec 64)
    (output : ScalarBytes) (rollback : Prop) : Prop :=
  match Fr.fromBytesBE input with
  | .ok element => status = 0 ∧ ofLE output < modulus ∧ decode output = element
  | .error _ => status = 10 ∧ rollback

private theorem exact_contract (input : ScalarBytes) (status : BitVec 64)
    (output : ScalarBytes) (rollback : Prop) :
    PinnedResult input status output rollback → contract input status output rollback := fun h => h

-- The registered calls use the original CPU and authority. Their invocation
-- contracts specify permissions on the call regions.
namespace ARM64

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

example : Stateless.Equal kzg_fr_from_bytes.requirements := kzg_fr_from_bytes.equal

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

example {base} (c : Invocation base) (out : Arm64.State) (r : PinnedNativeResult c out) :
    out.pc = c.cpu.readReg64 .lr ∧ out.status = .Running ∧ ModeledCPUABI c.cpu out ∧
    contract (digestAt c.cpu.mem (c.cpu.readReg64 .x0)) (out.readReg64 .x0)
      (encode (readLimbs out.mem (outputRegion c.cpu).base))
      (∀ p, (outputRegion c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p) ∧
    (∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →
      out.mem.cells p = c.cpu.mem.cells p) :=
  ⟨r.1.returns, r.1.running, r.1.abi, exact_contract _ _ _ _ r.2, r.1.frame⟩

example {base} (c : Invocation base) (env : c.Environment) (fpcr : BitVec 32) :
    ∃ out events, FramedSchedule (imageAt base) env modelStep (modelEnvironment env) 0
        ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩ ∧ events.length ≤ 268 ∧ PinnedNativeResult c out :=
  referenceWithFPCR c env fpcr

end ARM64

namespace X86_64

open X86
open Crypto.X86_64 (platformState savedReg Event byteView)
open Crypto.P256.ModAdd.X86_64 (readLimbs)

example : Stateless.Equal kzg_fr_from_bytes.requirements := kzg_fr_from_bytes.equal

example {base} (c : Invocation base) :
    inputRegion c.cpu = ⟨c.cpu.regs.get .rdi, 32⟩ ∧
    outputRegion c.cpu = ⟨c.cpu.regs.get .rsi, 32⟩ ∧
    (outputRegion c.cpu).Disjoint (inputRegion c.cpu) ∧
    ownedStack c.cpu = ⟨c.cpu.regs.get .rsp - 136, 136⟩ ∧
    linkageRegion c.cpu = ⟨c.cpu.regs.get .rsp, 8⟩ :=
  ⟨rfl, rfl, c.outputInput, rfl, rfl⟩

example {base} (c : Invocation base) (env : c.Environment) events out cost
    (run : specification.costed c env () events out cost) :
    LinkedSchedule base c.authority env 0 c.cpu events out ∧ cost = events.length := run

example {base} (c : Invocation base) (env : c.Environment) events out
    (run : specification.scheduled c env events out) :
    LinkedSchedule base c.authority env 0 c.cpu events out := run

example {base} (c : Invocation base) (out : Cpu) (r : PinnedNativeResult c out) :
    out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8 ∧ out.ms = none ∧
    (∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧
    platformState out = platformState c.cpu ∧
    contract (digestAt (byteView c.cpu.mem) (c.cpu.regs.get .rdi)) (out.regs.get .rax)
      (encode (readLimbs out.mem (outputRegion c.cpu).base))
      (∀ p, (outputRegion c.cpu).Contains p → out.mem.read p = c.cpu.mem.read p) ∧
    (∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →
      out.mem.read p = c.cpu.mem.read p) :=
  ⟨r.1.pc, r.1.stack, r.1.live, r.1.saved, r.1.platform, exact_contract _ _ _ _ r.2, r.1.frame⟩

end X86_64

namespace RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Kzg.FrFromDigest.RISCV64 (savedReg)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (Op)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

example : Stateless.Equal kzg_fr_from_bytes.requirements := kzg_fr_from_bytes.equal

example {base} (c : Invocation base) :
    inputRegion c.cpu = ⟨c.cpu.reg 10, 32⟩ ∧ outputRegion c.cpu = ⟨c.cpu.reg 11, 32⟩ ∧
    (outputRegion c.cpu).Disjoint (inputRegion c.cpu) ∧
    stackRegion c.cpu = ⟨c.cpu.reg 2 - 224, 224⟩ :=
  ⟨rfl, rfl, c.outputInput, rfl⟩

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

example {base} (c : Invocation base) (out : CPU) (r : PinnedNativeResult c out) :
    out.pc = c.cpu.reg 1 ∧ out.reg 2 = c.cpu.reg 2 ∧
    (∀ i : Fin 13, out.reg (savedReg i) = c.cpu.reg (savedReg i)) ∧
    (∀ reg ∈ ([3, 4] : List Crypto.RISCV64.Reg), out.reg reg = c.cpu.reg reg) ∧
    contract (digestAt c.cpu.mem (c.cpu.reg 10)) (out.reg 10)
      (encode (readLimbs out.mem (outputRegion c.cpu).base))
      (∀ p, (outputRegion c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p) ∧
    (∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p) :=
  ⟨r.1.pc, r.1.sp, r.1.calleeSaved, r.1.fixed, exact_contract _ _ _ _ r.2, r.1.frame⟩

end RISCV64
end Crypto.Kzg.FrFromBytes
