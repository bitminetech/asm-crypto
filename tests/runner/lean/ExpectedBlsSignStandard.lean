import Proofs.BlsSignEqual
import Reference.BlsSign

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

open Crypto.Baseline
open Crypto.BlsXmd.ARM64 (Same)

namespace Crypto.BlsSign

example (key : BlsSecretKey.KeyBytes) (m : ByteArray) :
    reference key m = EthLib.Cryptography.Bls.Exports.signExport (EthLib.Base.packBytes key) m := rfl

example (m : ByteArray) : required m = 8192 + m.size := rfl

namespace ARM64
open Stages

example : Stateless.Equal specification.requirements := bls_sign.equal

example {base} (c : Call base) (env : c.Environment) (log : List Crypto.ARM64.Imported.InstructionObservation) (out : Crypto.ARM64.CallFrame.State)
    (run : specification.scheduled c env log out) :
    Crypto.BlsXmd.ARM64.Schedule (Stages.image base c.info.context) env c.info.context.image.fast
      c.info.context.sha Crypto.Kzg.FrPow.ARM64.modelStep (Crypto.Kzg.FrPow.ARM64.modelEnvironment env)
      0 ⟨c.cpu,c.fpcr⟩ log out := run

example {base} (c : Call base) :
    3136 ≤ c.cpu.sp.toNat := c.initial.entry.inputs.room.available

example {base} (c : Call base) :
    specification.stepBound c =
      150 + (13 + (23 + c.info.hash.plan.workerCost + 227377351 + 7)) + 2 + (7 + 10108866) + (7 + 239644) + 22 := by
  have suffix : BlsHashToG2Point.ARM64.Stages.suffixBound = 227377351 := by decide +kernel
  have multiply : BlsG2Mul.ARM64.stepsBound = 10108866 := by decide +kernel
  have compress : Stages.compressBound = 239644 := by decide +kernel
  rw [← suffix, ← multiply, ← compress]
  rfl

example {base} (c d : Call base) (same : specification.samePublic c d) :
    c.info = d.info ∧ c.cpu.sp = d.cpu.sp ∧
      c.cpu.readReg64 .lr = d.cpu.readReg64 .lr ∧
      BlsSkToPk.accepted (Stages.inputKey c.info.layout c.cpu) =
        BlsSkToPk.accepted (Stages.inputKey d.info.layout d.cpu) := same

example {base} (c : Call base) (out : Crypto.ARM64.CallFrame.State) (h : specification.result c out) :
    out.cpu.readReg64 .x0 = status (Stages.inputKey c.info.layout c.cpu) c.info.layout.msg c.info.layout.scratch.bytes ∧
    (c.info.layout.fits → out.cpu.readReg64 .x0 ≠ 1#64) ∧
    ((BlsSecretKey.reference (Stages.inputKey c.info.layout c.cpu)).isSome = true → ¬c.info.layout.fits → out.cpu.readReg64 .x0 = 1#64) ∧
    (BlsSecretKey.reference (Stages.inputKey c.info.layout c.cpu) = none → out.cpu.readReg64 .x0 = 4#64) ∧
    (out.cpu.readReg64 .x0 = 0#64 → reference (Stages.inputKey c.info.layout c.cpu) c.info.layout.msg =
      .ok (EthLib.Base.packBytes (BlsG2Compress.outputBytes out.cpu.mem c.info.layout.output))) ∧
    (out.cpu.readReg64 .x0 ≠ 0#64 → out.cpu.readReg64 .x0 ≠ 1#64 → ∃ err, reference (Stages.inputKey c.info.layout c.cpu) c.info.layout.msg = .error err) ∧
    (out.cpu.readReg64 .x0 ≠ 0#64 → Same c.cpu.mem out.cpu.mem c.info.layout.out) ∧
    (out.cpu.readReg64 .x0 = 1#64 ∨ out.cpu.readReg64 .x0 = 4#64 → Same c.cpu.mem out.cpu.mem c.info.layout.scratch) ∧
    out.cpu.mem.read64 c.info.layout.scratch.base = c.cpu.mem.read64 c.info.layout.scratch.base :=
  ⟨h.published.status,h.published.sufficient,h.published.insufficient,h.published.invalid,
    h.published.result,h.published.rejected,h.published.failure,h.published.early,h.published.header⟩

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

example : Stateless.Equal specification.requirements := bls_sign.equal

example {base} (c : Call base) (env : c.Environment) (log : List (List Crypto.RISCV64.Access)) (out : Crypto.RISCV64.CPU)
    (run : specification.scheduled c env log out) :
    ∃ final serial, Stages.Serial base c.info.sc c.info.hash c.info.msg c.info.dst c.cpu log serial ∧
      Stages.Scheduled env.toAmbient 0 env.machine c.cpu c.cpu log final serial out ∧
      Crypto.RISCV64.SailPort.StateAgrees final out ∧
      Crypto.RISCV64.SailPort.SystemRegistersAgree env.machine final := run

example {base} (c : Call base) :
    3232 ≤ (c.cpu.reg 2#5).toNat := c.initial.entry.inputs.room.available

example {base} (c : Call base) :
    specification.stepBound c =
      150 + (13 + (31 + c.info.hash.plan.workerCost + 521987561 + 15)) + 2 + (7 + 23270969) + (7 + 519200) + 22 := by
  have suffix : BlsHashToG2Point.RISCV64.Stages.suffixBound = 521987561 := by decide +kernel
  have multiply : BlsG2Mul.Standard.RISCV64.stepsBound = 23270969 := by decide +kernel
  have compress : Stages.compressBound = 519200 := by decide +kernel
  rw [← suffix, ← multiply, ← compress]
  rfl

example {base} (c d : Call base) (same : specification.samePublic c d) :
    c.info = d.info ∧ c.cpu.reg 2#5 = d.cpu.reg 2#5 ∧
      c.cpu.reg 1#5 = d.cpu.reg 1#5 ∧
      BlsSkToPk.accepted (Stages.inputKey c.info.layout c.cpu) =
        BlsSkToPk.accepted (Stages.inputKey d.info.layout d.cpu) := same

example {base} (c : Call base) (out : Crypto.RISCV64.CPU) (h : specification.result c out) :
    out.reg 10#5 = status (Stages.inputKey c.info.layout c.cpu) c.info.layout.msg c.info.layout.scratch.bytes ∧
    (c.info.layout.fits → out.reg 10#5 ≠ 1#64) ∧
    ((BlsSecretKey.reference (Stages.inputKey c.info.layout c.cpu)).isSome = true → ¬c.info.layout.fits → out.reg 10#5 = 1#64) ∧
    (BlsSecretKey.reference (Stages.inputKey c.info.layout c.cpu) = none → out.reg 10#5 = 4#64) ∧
    (out.reg 10#5 = 0#64 → reference (Stages.inputKey c.info.layout c.cpu) c.info.layout.msg =
      .ok (EthLib.Base.packBytes (BlsG2Compress.outputBytes out.mem c.info.layout.output))) ∧
    (out.reg 10#5 ≠ 0#64 → out.reg 10#5 ≠ 1#64 → ∃ err, reference (Stages.inputKey c.info.layout c.cpu) c.info.layout.msg = .error err) ∧
    (out.reg 10#5 ≠ 0#64 → Same c.cpu.mem out.mem c.info.layout.out) ∧
    (out.reg 10#5 = 1#64 ∨ out.reg 10#5 = 4#64 → Same c.cpu.mem out.mem c.info.layout.scratch) ∧
    out.mem.read64 c.info.layout.scratch.base = c.cpu.mem.read64 c.info.layout.scratch.base :=
  ⟨h.published.status,h.published.sufficient,h.published.insufficient,h.published.invalid,
    h.published.result,h.published.rejected,h.published.failure,h.published.early,h.published.header⟩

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

example : Stateless.Equal (@specification ⟨false⟩).requirements := bls_sign.equal
example : Stateless.Equal (@specification ⟨true⟩).requirements := ADX.bls_sign.equal

section
local instance : Crypto.BlsG2Double.X86_64.FeatureProfile := ⟨false⟩
example {base} (c : Call base) :
    specification.stepBound c =
      150 + (13 + (21 + c.info.hash.plan.workerCost + 360595591 + 8)) + 2 + (7 + 15326756) + (7 + 513451) + 22 := by
  have suffix : BlsHashToG2Point.X86_64.Stages.suffixBound = 360595591 := by decide +kernel
  have multiply : BlsG2Mul.Standard.X86_64.stepsBound = 15326756 := by decide +kernel
  have compress : Stages.compressBound = 513451 := by decide +kernel
  rw [← suffix, ← multiply, ← compress]
  rfl
end

section
local instance : Crypto.BlsG2Double.X86_64.FeatureProfile := ⟨true⟩
example {base} (c : Call base) :
    specification.stepBound c =
      150 + (13 + (21 + c.info.hash.plan.workerCost + 274208731 + 8)) + 2 + (7 + 11051258) + (7 + 513451) + 22 := by
  have suffix : BlsHashToG2Point.X86_64.Stages.suffixBound = 274208731 := by decide +kernel
  have multiply : BlsG2Mul.Standard.X86_64.stepsBound = 11051258 := by decide +kernel
  have compress : Stages.compressBound = 513451 := by decide +kernel
  rw [← suffix, ← multiply, ← compress]
  rfl
end

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

example {base} (c : Call base) (env : c.Environment) (log : List Crypto.X86_64.Event) (out : X86.Cpu)
    (run : specification.scheduled c env log out) :
    Stages.Scheduled base c.info.context c.info.auth env 0 c.cpu log out := run

example {base} (c : Call base) :
    2904 ≤ (c.cpu.regs.get .rsp).toNat := c.initial.entry.inputs.room.available

example {base} (c d : Call base) (same : specification.samePublic c d) :
    c.info = d.info ∧ c.cpu.regs.get .rsp = d.cpu.regs.get .rsp ∧
      c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) = d.cpu.mem.readSize .q (d.cpu.regs.get .rsp) ∧
      BlsSkToPk.accepted (Stages.inputKey c.info.layout c.cpu) =
        BlsSkToPk.accepted (Stages.inputKey d.info.layout d.cpu) := same

example {base} (c : Call base) (out : X86.Cpu) (h : specification.result c out) :
    out.regs.get .rax = status (Stages.inputKey c.info.layout c.cpu) c.info.layout.msg c.info.layout.scratch.bytes ∧
    (c.info.layout.fits → out.regs.get .rax ≠ 1#64) ∧
    ((BlsSecretKey.reference (Stages.inputKey c.info.layout c.cpu)).isSome = true → ¬c.info.layout.fits → out.regs.get .rax = 1#64) ∧
    (BlsSecretKey.reference (Stages.inputKey c.info.layout c.cpu) = none → out.regs.get .rax = 4#64) ∧
    (out.regs.get .rax = 0#64 → reference (Stages.inputKey c.info.layout c.cpu) c.info.layout.msg =
      .ok (EthLib.Base.packBytes (BlsG2Compress.outputBytes (Crypto.X86_64.byteView out.mem) c.info.layout.output))) ∧
    (out.regs.get .rax ≠ 0#64 → out.regs.get .rax ≠ 1#64 → ∃ err, reference (Stages.inputKey c.info.layout c.cpu) c.info.layout.msg = .error err) ∧
    (out.regs.get .rax ≠ 0#64 → Same (Crypto.X86_64.byteView c.cpu.mem) (Crypto.X86_64.byteView out.mem) c.info.layout.out) ∧
    (out.regs.get .rax = 1#64 ∨ out.regs.get .rax = 4#64 → Same (Crypto.X86_64.byteView c.cpu.mem) (Crypto.X86_64.byteView out.mem) c.info.layout.scratch) ∧
    (Crypto.X86_64.byteView out.mem).read64 c.info.layout.scratch.base = (Crypto.X86_64.byteView c.cpu.mem).read64 c.info.layout.scratch.base :=
  ⟨h.published.status,h.published.sufficient,h.published.insufficient,h.published.invalid,
    h.published.result,h.published.rejected,h.published.failure,h.published.early,h.published.header⟩

example {base} (c : Call base) (out : X86.Cpu) (h : specification.result c out) :
    (∀ q, c.info.sc.shared q → (Crypto.X86_64.byteView out.mem).cells q = (Crypto.X86_64.byteView c.cpu.mem).cells q) ∧
    out.ms = none ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    Crypto.X86_64.SHA.stablePlatform out = Crypto.X86_64.SHA.stablePlatform c.cpu ∧
    (∀ i : Fin 6, out.regs.get (Crypto.X86_64.savedReg i) = c.cpu.regs.get (Crypto.X86_64.savedReg i)) :=
  ⟨h.published.shared c.protection c.initial.entry.inputs.room.valid,h.abi.live,h.abi.pc,h.abi.stack,h.platform,h.abi.preserved⟩

end X86_64

end Crypto.BlsSign
