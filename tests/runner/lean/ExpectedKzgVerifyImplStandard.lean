import Proofs.KzgVerifyImplEqual
import Reference.KzgVerifyImpl

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency true

open Crypto.Baseline

namespace Crypto.Kzg.VerifyImpl

example (v : Input) : reference v =
    EthLib.Cryptography.Kzg.verifyKzgProofWith v.setup v.commitment v.z v.y v.proof := rfl

namespace ARM64
open Stages

example : Stateless.Equal specification.requirements := kzg_verify_impl.equal

example {base} (c : Call base) :
    specification.stepBound c = 80822930 := by
  change Stages.instructionBound = _
  decide +kernel

example {base} (c : Call base) :
    c.cpu.readReg64 .x0 = c.info.layout.setup ∧
    c.cpu.readReg64 .x1 = c.info.layout.area ∧
    c.cpu.readReg64 .x2 = c.info.layout.valid ∧
    (stack c.cpu).full.bytes = 3952 ∧ c.info.layout.state.bytes = 5864 ∧
    c.info.layout.key.bytes = 288 ∧ c.info.layout.out.bytes = 8 ∧
    Operands c.info.layout (memory c.cpu) c.info.arg := by
  have h := c.initial.entry
  exact ⟨h.regs.setup,h.regs.area,h.regs.output,rfl,rfl,rfl,rfl,h.data⟩

example {base} (c d : Call base) (h : specification.samePublic c d) :
    c.info = d.info ∧ c.cpu.sp = d.cpu.sp :=
  ⟨h.1,h.2.sp⟩

example {base} (c : Call base) (env : c.Environment) (log : List Crypto.ARM64.Imported.InstructionObservation) (out : Crypto.ARM64.CallFrame.State)
    (h : specification.scheduled c env log out) :
    Crypto.Kzg.FrPow.ARM64.FramedSchedule (image base) env Crypto.Kzg.FrPow.ARM64.modelStep
      (Crypto.Kzg.FrPow.ARM64.modelEnvironment env) 0 ⟨c.cpu,c.fpcr⟩ log out := h

example {base} (c : Call base) (out : Crypto.ARM64.CallFrame.State) (h : specification.result c out) :
    out.cpu.pc = c.cpu.readReg64 .lr ∧ out.cpu.status = .Running ∧
    BlsXmd.ARM64.ProfileABI false c.cpu out.cpu ∧ out.fpcr = c.fpcr :=
  ⟨h.returned,h.live,h.abi,h.fpcr⟩

example {base} (c : Call base) (out : Crypto.ARM64.CallFrame.State) (h : specification.result c out) :
    out.cpu.mem.read64 c.info.layout.valid =
      (if EthLib.Cryptography.Kzg.verifyKzgProofWith c.info.arg.setup c.info.arg.commitment
        c.info.arg.z c.info.arg.y c.info.arg.proof then 1 else 0) ∧
    (∀ p, c.info.sc.protected p → ¬owned c.info.layout (stack c.cpu) p →
      out.cpu.mem.cells p = (memory c.cpu).cells p) :=
  ⟨h.published.ethlib,h.published.frame⟩

end ARM64

namespace RISCV64
open Stages

example : Stateless.Equal specification.requirements := kzg_verify_impl.equal

example {base} (c : Call base) :
    specification.stepBound c = 195849860 := by
  change Stages.instructionBound = _
  decide +kernel

example {base} (c : Call base) :
    c.cpu.reg 10#5 = c.info.layout.setup ∧
    c.cpu.reg 11#5 = c.info.layout.area ∧
    c.cpu.reg 12#5 = c.info.layout.valid ∧
    (stack c.cpu).full.bytes = 4064 ∧ c.info.layout.state.bytes = 5864 ∧
    c.info.layout.key.bytes = 288 ∧ c.info.layout.out.bytes = 8 ∧
    Operands c.info.layout (memory c.cpu) c.info.arg := by
  have h := c.initial.entry
  exact ⟨h.regs.setup,h.regs.area,h.regs.output,rfl,rfl,rfl,rfl,h.data⟩

example {base} (c d : Call base) (h : specification.samePublic c d) :
    c.info = d.info ∧ c.cpu.reg 2#5 = d.cpu.reg 2#5 :=
  ⟨h.1,h.2.2.sp⟩

example {base} (c : Call base) (env : c.Environment) (log : List (List Crypto.BlsFp12Frobenius.RISCV64.Observation)) (out : Crypto.RISCV64.CPU)
    (h : specification.scheduled c env log out) :
    ∃ final serial, Journey base c.info.sc c.cpu log serial ∧
      Scheduled env.toAmbient 0 env.machine c.cpu log final out ∧
      Crypto.RISCV64.SailPort.StateAgrees final out ∧
      Crypto.RISCV64.SailPort.SystemRegistersAgree env.machine final := h

example {base} (c : Call base) (out : Crypto.RISCV64.CPU) (h : specification.result c out) :
    out.pc = c.cpu.reg 1 ∧ BlsXmd.RISCV64.ABI c.cpu out := ⟨h.returned,h.abi⟩

example {base} (c : Call base) (out : Crypto.RISCV64.CPU) (h : specification.result c out) :
    out.mem.read64 c.info.layout.valid =
      (if EthLib.Cryptography.Kzg.verifyKzgProofWith c.info.arg.setup c.info.arg.commitment
        c.info.arg.z c.info.arg.y c.info.arg.proof then 1 else 0) ∧
    (∀ p, c.info.sc.protected p → ¬owned c.info.layout (stack c.cpu) p →
      out.mem.cells p = (memory c.cpu).cells p) :=
  ⟨h.published.ethlib,h.published.frame⟩

end RISCV64

namespace X86_64
open Stages

example : Stateless.Equal (@specification ⟨false⟩).requirements := kzg_verify_impl.equal

example {base} (c : @Call ⟨false⟩ base) :
    (@specification ⟨false⟩).stepBound c = 129737876 := by
  change @Stages.instructionBound ⟨false⟩ = _
  decide +kernel

example : Stateless.Equal (@specification ⟨true⟩).requirements := ADX.kzg_verify_impl.equal

example {base} (c : @Call ⟨true⟩ base) :
    (@specification ⟨true⟩).stepBound c = 94047158 := by
  change @Stages.instructionBound ⟨true⟩ = _
  decide +kernel

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

example {base} (c : Call base) :
    c.cpu.regs.get .rdi = c.info.layout.setup ∧
    c.cpu.regs.get .rsi = c.info.layout.area ∧
    c.cpu.regs.get .rdx = c.info.layout.valid ∧
    (stack c.cpu).full.bytes = 3752 ∧ c.info.layout.state.bytes = 5864 ∧
    c.info.layout.key.bytes = 288 ∧ c.info.layout.out.bytes = 8 ∧
    Operands c.info.layout (memory c.cpu) c.info.arg := by
  have h := c.initial.entry
  exact ⟨h.regs.setup,h.regs.area,h.regs.output,rfl,rfl,rfl,rfl,h.data⟩

example {base} (c d : Call base) (h : specification.samePublic c d) :
    c.info = d.info ∧ c.cpu.regs.get .rsp = d.cpu.regs.get .rsp :=
  ⟨h.1,h.2.2.sp⟩

example {base} (c : Call base) (env : c.Environment) (log : List Crypto.X86_64.Event) (out : X86.Cpu)
    (h : specification.scheduled c env log out) :
    Scheduled base c.info.auth env 0 c.cpu log out := h

example {base} (c : Call base) (out : X86.Cpu) (h : specification.result c out) :
    BlsXmd.X86_64.Returned c.cpu out ∧
    Crypto.X86_64.SHA.stablePlatform out = Crypto.X86_64.SHA.stablePlatform c.cpu := ⟨h.abi,h.platform⟩

example {base} (c : Call base) (out : X86.Cpu) (h : specification.result c out) :
    (memory out).read64 c.info.layout.valid =
      (if EthLib.Cryptography.Kzg.verifyKzgProofWith c.info.arg.setup c.info.arg.commitment
        c.info.arg.z c.info.arg.y c.info.arg.proof then 1 else 0) ∧
    (∀ p, c.info.sc.protected p → ¬owned c.info.layout (stack c.cpu) p →
      (memory out).cells p = (memory c.cpu).cells p) :=
  ⟨h.published.ethlib,h.published.frame⟩

end X86_64

end Crypto.Kzg.VerifyImpl
