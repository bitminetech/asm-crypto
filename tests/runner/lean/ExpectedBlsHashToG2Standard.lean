import Proofs.BlsHashToG2Equal
import Reference.BlsHashToG2

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

open Crypto.Baseline
open Crypto.BlsXmd.ARM64 (Same)

namespace Crypto.BlsHashToG2

example (m d : ByteArray) :
    reference m d = EthLib.Cryptography.Bls.Exports.hashToG2Export m d := rfl

namespace ARM64
open Stages

example : Stateless.Equal specification.requirements := bls_hash_to_g2.equal

example {base} (c : Call base) (env : c.Environment) (log : List Crypto.ARM64.Imported.InstructionObservation) (out : Crypto.ARM64.CallFrame.State)
    (run : specification.scheduled c env log out) :
    Crypto.BlsXmd.ARM64.Schedule (Stages.image base c.info.context) env c.info.context.image.fast
      c.info.context.sha Crypto.Kzg.FrPow.ARM64.modelStep (Crypto.Kzg.FrPow.ARM64.modelEnvironment env)
      0 ⟨c.cpu,c.fpcr⟩ log out := run

example {base} (c : Call base) :
    3296 ≤ c.cpu.sp.toNat := c.initial.entry.inputs.room.available

example {base} (c : Call base) :
    specification.stepBound c = 25 + (23 + c.info.hash.plan.workerCost + 227377351 + 7) + 96 + (6 + 237465) + 2113 := rfl

example {base} (c d : Call base) (same : specification.samePublic c d) :
    c.info = d.info ∧ c.cpu.sp = d.cpu.sp ∧
      c.cpu.readReg64 .lr = d.cpu.readReg64 .lr := same

example {base} (c : Call base) (out : Crypto.ARM64.CallFrame.State) (h : specification.result c out) :
    out.cpu.readReg64 .x0 = status c.info.layout.msg c.info.layout.dst c.info.layout.scratch.bytes ∧
    (c.info.layout.fits → out.cpu.readReg64 .x0 ≠ 1#64) ∧
    (¬c.info.layout.fits → out.cpu.readReg64 .x0 = 1#64) ∧
    (out.cpu.readReg64 .x0 = 0#64 → ∃ b, reference c.info.layout.msg c.info.layout.dst = .ok b ∧
      b.data.toList = fields out.cpu.mem c.info.layout.output) ∧
    (out.cpu.readReg64 .x0 ≠ 0#64 → Same c.cpu.mem out.cpu.mem c.info.layout.out) ∧
    (out.cpu.readReg64 .x0 = 1#64 → Same c.cpu.mem out.cpu.mem c.info.layout.scratch) ∧
    out.cpu.mem.read64 c.info.layout.scratch.base = c.cpu.mem.read64 c.info.layout.scratch.base :=
  ⟨h.published.status,h.published.sufficient,h.published.insufficient,h.published.result,
    h.published.failure,h.published.short,h.published.header⟩

example {base} (c : Call base) (out : Crypto.ARM64.CallFrame.State) (h : specification.result c out) :
    (∀ q, c.info.sc.shared q → out.cpu.mem.cells q = c.cpu.mem.cells q) ∧
    out.fpcr = c.fpcr ∧ out.cpu.status = .Running ∧ out.cpu.pc = c.cpu.readReg64 .lr ∧
    out.cpu.sp = c.cpu.sp ∧ Crypto.ARM64.Imported.nonvolatile out.cpu = Crypto.ARM64.Imported.nonvolatile c.cpu ∧
    Crypto.ARM64.SHA.PreservedVectors c.cpu out.cpu ∧ out.cpu.fpsr = c.cpu.fpsr ∧
    out.cpu.tpidrEl0 = c.cpu.tpidrEl0 :=
  ⟨h.published.shared c.protection c.initial.entry.inputs.room.valid,h.fpcr,h.live,h.returned,h.abi.stack,h.abi.nonvolatile,
    h.abi.vectors,h.abi.fpsr,h.abi.threadPointer⟩

end ARM64

namespace RISCV64
open Stages

example : Stateless.Equal specification.requirements := bls_hash_to_g2.equal

example {base} (c : Call base) (env : c.Environment) (log : List (List Crypto.RISCV64.Access)) (out : Crypto.RISCV64.CPU)
    (run : specification.scheduled c env log out) :
    ∃ final serial, Stages.Serial base c.info.sc c.info.hash c.info.msg c.info.dst c.cpu log serial ∧
      Stages.Scheduled env.toAmbient 0 env.machine c.cpu c.cpu log final serial out ∧
      Crypto.RISCV64.SailPort.StateAgrees final out ∧
      Crypto.RISCV64.SailPort.SystemRegistersAgree env.machine final := run

example {base} (c : Call base) :
    3392 ≤ (c.cpu.reg 2#5).toNat := c.initial.entry.inputs.room.available

example {base} (c : Call base) :
    specification.stepBound c = 31 + (31 + c.info.hash.plan.workerCost + 521987561 + 15) + 96 + (6 + 515099) + 4008 := rfl

example {base} (c d : Call base) (same : specification.samePublic c d) :
    c.info = d.info ∧ c.cpu.reg 2#5 = d.cpu.reg 2#5 ∧
      c.cpu.reg 1#5 = d.cpu.reg 1#5 := same

example {base} (c : Call base) (out : Crypto.RISCV64.CPU) (h : specification.result c out) :
    out.reg 10#5 = status c.info.layout.msg c.info.layout.dst c.info.layout.scratch.bytes ∧
    (c.info.layout.fits → out.reg 10#5 ≠ 1#64) ∧
    (¬c.info.layout.fits → out.reg 10#5 = 1#64) ∧
    (out.reg 10#5 = 0#64 → ∃ b, reference c.info.layout.msg c.info.layout.dst = .ok b ∧
      b.data.toList = fields out.mem c.info.layout.output) ∧
    (out.reg 10#5 ≠ 0#64 → Same c.cpu.mem out.mem c.info.layout.out) ∧
    (out.reg 10#5 = 1#64 → Same c.cpu.mem out.mem c.info.layout.scratch) ∧
    out.mem.read64 c.info.layout.scratch.base = c.cpu.mem.read64 c.info.layout.scratch.base :=
  ⟨h.published.status,h.published.sufficient,h.published.insufficient,h.published.result,
    h.published.failure,h.published.short,h.published.header⟩

example {base} (c : Call base) (out : Crypto.RISCV64.CPU) (h : specification.result c out) :
    (∀ q, c.info.sc.shared q → out.mem.cells q = c.cpu.mem.cells q) ∧
    out.pc = c.cpu.reg 1#5 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧
    out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5 ∧
    (∀ i : Fin 13, out.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register =
      c.cpu.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register) :=
  ⟨h.published.shared c.protection c.initial.entry.inputs.room.valid,h.returned,h.abi.stack,h.abi.gp,h.abi.tp,h.abi.saved⟩

end RISCV64

namespace X86_64
open Stages

example : Stateless.Equal (@specification ⟨false⟩).requirements := bls_hash_to_g2.equal
example : Stateless.Equal (@specification ⟨true⟩).requirements := ADX.bls_hash_to_g2.equal

section
local instance : Crypto.BlsG2Double.X86_64.FeatureProfile := ⟨false⟩
example {base} (c : Call base) :
    specification.stepBound c =
      22 + (21 + c.info.hash.plan.workerCost + 360595591 + 8) + 96 + (6 + 510650) + 2721 := by
  have suffix : BlsHashToG2Point.X86_64.Stages.suffixBound = 360595591 := by decide +kernel
  have affine : @BlsG2Affine.X86_64.instructionBound ⟨false⟩ = 510650 := by decide +kernel
  have publish : Stages.publishBound = 2721 := by decide +kernel
  rw [← suffix, ← affine, ← publish]
  rfl
end

section
local instance : Crypto.BlsG2Double.X86_64.FeatureProfile := ⟨true⟩
example {base} (c : Call base) :
    specification.stepBound c =
      22 + (21 + c.info.hash.plan.workerCost + 274208731 + 8) + 96 + (6 + 507320) + 2721 := by
  have suffix : BlsHashToG2Point.X86_64.Stages.suffixBound = 274208731 := by decide +kernel
  have affine : @BlsG2Affine.X86_64.instructionBound ⟨true⟩ = 507320 := by decide +kernel
  have publish : Stages.publishBound = 2721 := by decide +kernel
  rw [← suffix, ← affine, ← publish]
  rfl
end

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

example {base} (c : Call base) (env : c.Environment) (log : List Crypto.X86_64.Event) (out : X86.Cpu)
    (run : specification.scheduled c env log out) :
    Stages.Scheduled base c.info.context c.info.auth env 0 c.cpu log out := run

example {base} (c : Call base) :
    3064 ≤ (c.cpu.regs.get .rsp).toNat := c.initial.entry.inputs.room.available

example {base} (c d : Call base) (same : specification.samePublic c d) :
    c.info = d.info ∧ c.cpu.regs.get .rsp = d.cpu.regs.get .rsp ∧
      c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) = d.cpu.mem.readSize .q (d.cpu.regs.get .rsp) := same

example {base} (c : Call base) (out : X86.Cpu) (h : specification.result c out) :
    out.regs.get .rax = status c.info.layout.msg c.info.layout.dst c.info.layout.scratch.bytes ∧
    (c.info.layout.fits → out.regs.get .rax ≠ 1#64) ∧
    (¬c.info.layout.fits → out.regs.get .rax = 1#64) ∧
    (out.regs.get .rax = 0#64 → ∃ b, reference c.info.layout.msg c.info.layout.dst = .ok b ∧
      b.data.toList = fields (Crypto.X86_64.byteView out.mem) c.info.layout.output) ∧
    (out.regs.get .rax ≠ 0#64 → Same (Crypto.X86_64.byteView c.cpu.mem) (Crypto.X86_64.byteView out.mem) c.info.layout.out) ∧
    (out.regs.get .rax = 1#64 → Same (Crypto.X86_64.byteView c.cpu.mem) (Crypto.X86_64.byteView out.mem) c.info.layout.scratch) ∧
    (Crypto.X86_64.byteView out.mem).read64 c.info.layout.scratch.base = (Crypto.X86_64.byteView c.cpu.mem).read64 c.info.layout.scratch.base :=
  ⟨h.published.status,h.published.sufficient,h.published.insufficient,h.published.result,
    h.published.failure,h.published.short,h.published.header⟩

example {base} (c : Call base) (out : X86.Cpu) (h : specification.result c out) :
    (∀ q, c.info.sc.shared q → (Crypto.X86_64.byteView out.mem).cells q = (Crypto.X86_64.byteView c.cpu.mem).cells q) ∧
    out.ms = none ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    Crypto.X86_64.SHA.stablePlatform out = Crypto.X86_64.SHA.stablePlatform c.cpu ∧
    (∀ i : Fin 6, out.regs.get (Crypto.X86_64.savedReg i) = c.cpu.regs.get (Crypto.X86_64.savedReg i)) :=
  ⟨h.published.shared c.protection c.initial.entry.inputs.room.valid,h.abi.live,h.abi.pc,h.abi.stack,h.platform,h.abi.preserved⟩

end X86_64

end Crypto.BlsHashToG2
