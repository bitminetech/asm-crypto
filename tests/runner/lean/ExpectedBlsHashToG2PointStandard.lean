import Proofs.BlsHashToG2PointEqual
import Reference.BlsHashToG2Point

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

open Crypto.Baseline
open Crypto.BlsG2Double (pointRegion readPoint decode)
open Crypto.BlsXmd.ARM64 (Same)

namespace Crypto.BlsHashToG2Point

example (m d : ByteArray) :
    reference m d = EthLib.Cryptography.Bls.HashToCurve.hashToG2 m d := rfl

namespace ARM64
open Stages

example : Stateless.Equal specification.requirements := bls_hash_to_g2_point.equal

example {base} (c : Call base) (env : c.Environment) (log : List Crypto.ARM64.Imported.InstructionObservation) (out : Crypto.ARM64.CallFrame.State)
    (run : specification.scheduled c env log out) :
    Crypto.BlsXmd.ARM64.Schedule (Stages.image base c.info.context) env c.info.context.image.fast
      c.info.context.sha Crypto.Kzg.FrPow.ARM64.modelStep (Crypto.Kzg.FrPow.ARM64.modelEnvironment env)
      0 ⟨c.cpu,c.fpcr⟩ log out := run

example {base} (c : Call base) :
    3008 ≤ c.cpu.sp.toNat := c.initial.inputs.room.available

example {base} (c : Call base) :
    specification.stepBound c = 23 + c.info.hash.plan.workerCost + 227377351 + 7 := rfl

example {base} (c d : Call base) (same : specification.samePublic c d) :
    c.info = d.info ∧ c.cpu.readReg64 .lr = d.cpu.readReg64 .lr := same

example {base} (c : Call base) (out : Crypto.ARM64.CallFrame.State) (h : specification.result c out) :
    out.cpu.readReg64 .x0 = (if (reference c.info.layout.msg
      c.info.layout.dst).toOption.isSome then 0 else 10) ∧
    (out.cpu.readReg64 .x0 = 0#64 → ∃ p, reference c.info.layout.msg
      c.info.layout.dst = .ok p ∧ EthLib.Cryptography.Bls.G1.projectiveEq
        (decode (readPoint out.cpu.mem c.info.layout.point)) p = true) ∧
    (out.cpu.readReg64 .x0 = 0#64 → Crypto.BlsG2Mul.Canonical out.cpu.mem c.info.layout.point) ∧
    (out.cpu.readReg64 .x0 ≠ 0#64 → Same c.cpu.mem out.cpu.mem (pointRegion c.info.layout.point)) :=
  ⟨h.published.answer.1,fun ok => (h.published.answer.2 ok).1,
    fun ok => (h.published.answer.2 ok).2,h.published.failure⟩

example {base} (c : Call base) (out : Crypto.ARM64.CallFrame.State) (h : specification.result c out) :
    (∀ q, c.info.sc.shared q → out.cpu.mem.cells q = c.cpu.mem.cells q) ∧
    out.fpcr = c.fpcr ∧ out.cpu.status = .Running ∧ out.cpu.pc = c.cpu.readReg64 .lr ∧
    out.cpu.sp = c.cpu.sp ∧ Crypto.ARM64.Imported.nonvolatile out.cpu = Crypto.ARM64.Imported.nonvolatile c.cpu ∧
    Crypto.ARM64.SHA.PreservedVectors c.cpu out.cpu ∧ out.cpu.fpsr = c.cpu.fpsr ∧
    out.cpu.tpidrEl0 = c.cpu.tpidrEl0 :=
  ⟨h.published.shared c.protection,h.fpcr,h.live,h.returned,h.abi.stack,h.abi.nonvolatile,
    h.abi.vectors,h.abi.fpsr,h.abi.threadPointer⟩

end ARM64

namespace RISCV64
open Stages

example : Stateless.Equal specification.requirements := bls_hash_to_g2_point.equal

example {base} (c : Call base) (env : c.Environment) (log : List (List Crypto.RISCV64.Access)) (out : Crypto.RISCV64.CPU)
    (run : specification.scheduled c env log out) :
    ∃ final serial, Stages.Serial base c.info.sc c.info.hash c.info.msg c.info.dst c.cpu log serial ∧
      Stages.Scheduled env.toAmbient 0 env.machine c.cpu c.cpu log final serial out ∧
      Crypto.RISCV64.SailPort.StateAgrees final out ∧
      Crypto.RISCV64.SailPort.SystemRegistersAgree env.machine final := run

example {base} (c : Call base) :
    3088 ≤ (c.cpu.reg 2#5).toNat := c.initial.inputs.room.available

example {base} (c : Call base) :
    specification.stepBound c = 31 + c.info.hash.plan.workerCost + 521987561 + 15 := rfl

example {base} (c d : Call base) (same : specification.samePublic c d) :
    c.info = d.info ∧ c.cpu.reg 1#5 = d.cpu.reg 1#5 := same

example {base} (c : Call base) (out : Crypto.RISCV64.CPU) (h : specification.result c out) :
    out.reg 10#5 = (if (reference c.info.layout.msg
      c.info.layout.dst).toOption.isSome then 0 else 10) ∧
    (out.reg 10#5 = 0#64 → ∃ p, reference c.info.layout.msg
      c.info.layout.dst = .ok p ∧ EthLib.Cryptography.Bls.G1.projectiveEq
        (decode (readPoint out.mem c.info.layout.point)) p = true) ∧
    (out.reg 10#5 = 0#64 → Crypto.BlsG2Mul.Canonical out.mem c.info.layout.point) ∧
    (out.reg 10#5 ≠ 0#64 → Same c.cpu.mem out.mem (pointRegion c.info.layout.point)) :=
  ⟨h.published.answer.1,fun ok => (h.published.answer.2 ok).1,
    fun ok => (h.published.answer.2 ok).2,h.published.failure⟩

example {base} (c : Call base) (out : Crypto.RISCV64.CPU) (h : specification.result c out) :
    (∀ q, c.info.sc.shared q → out.mem.cells q = c.cpu.mem.cells q) ∧
    out.pc = c.cpu.reg 1#5 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧
    out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5 ∧
    (∀ i : Fin 13, out.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register =
      c.cpu.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register) :=
  ⟨h.published.shared c.protection,h.returned,h.abi.stack,h.abi.gp,h.abi.tp,h.abi.saved⟩

end RISCV64

namespace X86_64
open Stages

example : Stateless.Equal (@specification ⟨false⟩).requirements := bls_hash_to_g2_point.equal
example : Stateless.Equal (@specification ⟨true⟩).requirements := ADX.bls_hash_to_g2_point.equal

example : @Stages.suffixBound ⟨false⟩ = 360595591 := by decide +kernel
example : @Stages.suffixBound ⟨true⟩ = 274208731 := by decide +kernel

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

example {base} (c : Call base) (env : c.Environment) (log : List Crypto.X86_64.Event) (out : X86.Cpu)
    (run : specification.scheduled c env log out) :
    Stages.Scheduled base c.info.context c.info.auth env 0 c.cpu log out := run

example {base} (c : Call base) :
    2808 ≤ (c.cpu.regs.get .rsp).toNat := c.initial.inputs.room.available

example {base} (c : Call base) :
    specification.stepBound c = 21 + c.info.hash.plan.workerCost + Stages.suffixBound + 8 := rfl

example {base} (c d : Call base) (same : specification.samePublic c d) :
    c.info = d.info ∧ c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) = d.cpu.mem.readSize .q (d.cpu.regs.get .rsp) := same

example {base} (c : Call base) (out : X86.Cpu) (h : specification.result c out) :
    out.regs.get .rax = (if (reference c.info.layout.msg
      c.info.layout.dst).toOption.isSome then 0 else 10) ∧
    (out.regs.get .rax = 0#64 → ∃ p, reference c.info.layout.msg
      c.info.layout.dst = .ok p ∧ EthLib.Cryptography.Bls.G1.projectiveEq
        (decode (readPoint (Crypto.X86_64.byteView out.mem) c.info.layout.point)) p = true) ∧
    (out.regs.get .rax = 0#64 → Crypto.BlsG2Mul.Canonical (Crypto.X86_64.byteView out.mem) c.info.layout.point) ∧
    (out.regs.get .rax ≠ 0#64 → Same (Crypto.X86_64.byteView c.cpu.mem) (Crypto.X86_64.byteView out.mem) (pointRegion c.info.layout.point)) :=
  ⟨h.published.answer.1,fun ok => (h.published.answer.2 ok).1,
    fun ok => (h.published.answer.2 ok).2,h.published.failure⟩

example {base} (c : Call base) (out : X86.Cpu) (h : specification.result c out) :
    (∀ q, c.info.sc.shared q → (Crypto.X86_64.byteView out.mem).cells q = (Crypto.X86_64.byteView c.cpu.mem).cells q) ∧
    out.ms = none ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    Crypto.X86_64.SHA.stablePlatform out = Crypto.X86_64.SHA.stablePlatform c.cpu ∧
    (∀ i : Fin 6, out.regs.get (Crypto.X86_64.savedReg i) = c.cpu.regs.get (Crypto.X86_64.savedReg i)) :=
  ⟨h.published.shared c.protection,h.abi.live,h.abi.pc,h.abi.stack,h.platform,h.abi.preserved⟩

end X86_64

end Crypto.BlsHashToG2Point
