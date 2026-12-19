import Proofs.KzgTrustedSetupOfBytesEqual
import Reference.KzgTrustedSetupOfBytes

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency true

open Crypto.Baseline
open EthLib.Cryptography.Kzg (TrustedSetup)

namespace Crypto.Kzg.TrustedSetupOfBytes

example (v : Input) : reference v =
    if Sized v then
      EthLib.Cryptography.Kzg.TrustedSetup.ofBytes (blocks 4096 48 v.lagrange) (blocks 4096 48 v.monomial) (blocks 65 96 v.second)
    else .error .invalidTrustedSetup := rfl

example (v : Input) : Sized v ↔
    v.lagrange.size = 196608 ∧ v.monomial.size = 196608 ∧ v.second.size = 6240 := Iff.rfl

example (v : Input) : status v = (match reference v with
    | .ok _ => 0 | .error _ => 21) := rfl

attribute [local irreducible] reference Points.setup

example {out m setup} (h : Settings out m setup) :
    ∃ p : Points, setup = p.setup ∧
      (∀ i : KzgBitReversal.Index 12, BlsG1Double.readPoint m (out + BitVec.ofNat 64 (144 * i.val)) =
        BlsG1Uncompress.encodePoint (p.lagrange (KzgBitReversal.reversed 12 i))) ∧
      (∀ i : Fin 4096, BlsG1Double.readPoint m (out + BitVec.ofNat 64 (589824 + 144 * i.val)) =
        BlsG1Uncompress.encodePoint (p.monomial i)) ∧
      (∀ i : Fin 65, BlsG2Double.readPoint m (out + BitVec.ofNat 64 (1179648 + 288 * i.val)) =
        BlsG2Uncompress.encodePoint (p.second i)) := by
  obtain ⟨p,eq,x,y,z⟩ := h
  exact ⟨p,eq,x,y,z⟩

namespace ARM64
open Stages

example : Stateless.Equal specification.requirements := kzg_trusted_setup_of_bytes.equal

example {base} (c : Call base) :
    specification.stepBound c = 5818823543 := by
  change Stages.instructionBound = _
  decide +kernel

example {base} (c : Call base) :
    c.cpu.readReg64 .x0 = c.info.layout.lagrange.area.base ∧
    c.cpu.readReg64 .x1 = c.info.layout.monomial.area.base ∧
    c.cpu.readReg64 .x2 = c.info.layout.second.area.base ∧
    c.cpu.readReg64 .x3 = c.info.layout.out ∧
    (stack c.cpu).full.bytes = 2016 ∧ (settings c.info.layout.out).bytes = 1198368 ∧
    Contents c.info.layout (memory c.cpu) := by
  have h := c.initial.entry
  exact ⟨h.regs.lagrange,h.regs.monomial,h.regs.second,h.regs.output,rfl,rfl,h.data⟩

example {base} (c d : Call base) (h : specification.samePublic c d) :
    c.info = d.info ∧ c.cpu.sp = d.cpu.sp :=
  ⟨h.1,h.2.sp⟩

example {base} (c : Call base) (env : c.Environment) (log : List Crypto.ARM64.Imported.InstructionObservation) (out : Crypto.ARM64.CallFrame.State)
    (h : specification.scheduled c env log out) :
    Crypto.Kzg.FrPow.ARM64.FramedSchedule (image base) env Crypto.Kzg.FrPow.ARM64.modelStep
      (Crypto.Kzg.FrPow.ARM64.modelEnvironment env) 0 ⟨c.cpu,c.fpcr⟩ log out := h

example {base} (c : Call base) (out : Crypto.ARM64.CallFrame.State) (h : specification.result c out) :
    out.cpu.pc = c.cpu.readReg64 .lr ∧ out.cpu.status = .Running ∧
    BlsXmd.ARM64.ProfileABI c.info.fast c.cpu out.cpu ∧ out.fpcr = c.fpcr :=
  ⟨h.returned,h.live,h.abi,h.fpcr⟩

example {base} (c : Call base) (out : Crypto.ARM64.CallFrame.State) (h : specification.result c out) :
    out.cpu.readReg64 .x0 = status c.info.input ∧
    (∀ setup, reference c.info.input = .ok setup → Settings c.info.layout.out out.cpu.mem setup) ∧
    (∀ p, c.info.sc.protected p → ¬(settings c.info.layout.out).Contains p →
      ¬(stack c.cpu).full.Contains p → out.cpu.mem.cells p = (memory c.cpu).cells p) :=
  ⟨h.published.statusEq,h.published.ethlib,h.published.frame⟩

end ARM64

namespace RISCV64
open Stages

example : Stateless.Equal specification.requirements := kzg_trusted_setup_of_bytes.equal

example {base} (c : Call base) :
    specification.stepBound c = 26629081025 := by
  change Stages.instructionBound = _
  decide +kernel

example {base} (c : Call base) :
    c.cpu.reg 10#5 = c.info.layout.lagrange.area.base ∧
    c.cpu.reg 11#5 = c.info.layout.monomial.area.base ∧
    c.cpu.reg 12#5 = c.info.layout.second.area.base ∧
    c.cpu.reg 13#5 = c.info.layout.out ∧
    (stack c.cpu).full.bytes = 2144 ∧ (settings c.info.layout.out).bytes = 1198368 ∧
    Contents c.info.layout (memory c.cpu) := by
  have h := c.initial.entry
  exact ⟨h.regs.lagrange,h.regs.monomial,h.regs.second,h.regs.output,rfl,rfl,h.data⟩

example {base} (c d : Call base) (h : specification.samePublic c d) :
    c.info = d.info ∧ c.cpu.reg 2#5 = d.cpu.reg 2#5 :=
  ⟨h.1,h.2.2.sp⟩

example {base} (c : Call base) (env : c.Environment) (log : List (List Crypto.RISCV64.Access)) (out : Crypto.RISCV64.CPU)
    (h : specification.scheduled c env log out) :
    ∃ final, Crypto.BlsClearCofactor.RISCV64.Retirement env.schedule 0 env.machine c.cpu log final out ∧
      Crypto.RISCV64.SailPort.StateAgrees final out ∧
      Crypto.RISCV64.SailPort.SystemRegistersAgree env.machine final := h

example {base} (c : Call base) (out : Crypto.RISCV64.CPU) (h : specification.result c out) :
    out.pc = c.cpu.reg 1 ∧ BlsXmd.RISCV64.ABI c.cpu out := ⟨h.returned,h.abi⟩

example {base} (c : Call base) (out : Crypto.RISCV64.CPU) (h : specification.result c out) :
    out.reg 10#5 = status c.info.input ∧
    (∀ setup, reference c.info.input = .ok setup → Settings c.info.layout.out out.mem setup) ∧
    (∀ p, c.info.sc.protected p → ¬(settings c.info.layout.out).Contains p →
      ¬(stack c.cpu).full.Contains p → out.mem.cells p = (memory c.cpu).cells p) :=
  ⟨h.published.statusEq,h.published.ethlib,h.published.frame⟩

end RISCV64

namespace X86_64
open Stages

example : Stateless.Equal (@specification ⟨false⟩).requirements := kzg_trusted_setup_of_bytes.equal

example {base} (c : @Call ⟨false⟩ base) :
    (@specification ⟨false⟩).stepBound c = 13175736226 := by
  change Stages.instructionBound false = _
  decide +kernel

example : Stateless.Equal (@specification ⟨true⟩).requirements := ADX.kzg_trusted_setup_of_bytes.equal

example {base} (c : @Call ⟨true⟩ base) :
    (@specification ⟨true⟩).stepBound c = 13162904848 := by
  change Stages.instructionBound true = _
  decide +kernel

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

example {base} (c : Call base) :
    c.cpu.regs.get .rdi = c.info.layout.lagrange.area.base ∧
    c.cpu.regs.get .rsi = c.info.layout.monomial.area.base ∧
    c.cpu.regs.get .rdx = c.info.layout.second.area.base ∧
    c.cpu.regs.get .rcx = c.info.layout.out ∧
    (stack c.cpu).full.bytes = 1880 ∧ (settings c.info.layout.out).bytes = 1198368 ∧
    Contents c.info.layout (memory c.cpu) := by
  have h := c.initial.entry
  exact ⟨h.regs.lagrange,h.regs.monomial,h.regs.second,h.regs.output,rfl,rfl,h.data⟩

example {base} (c d : Call base) (h : specification.samePublic c d) :
    c.info = d.info ∧ c.cpu.regs.get .rsp = d.cpu.regs.get .rsp :=
  ⟨h.1,h.2.2.sp⟩

example {base} (c : Call base) (env : c.Environment) (log : List Crypto.X86_64.Event) (out : X86.Cpu)
    (h : specification.scheduled c env log out) :
    Scheduled base Crypto.BlsG2Double.X86_64.hasADX c.info.auth env 0 c.cpu log out := h

example {base} (c : Call base) (out : X86.Cpu) (h : specification.result c out) :
    BlsXmd.X86_64.Returned c.cpu out ∧
    Crypto.X86_64.SHA.stablePlatform out = Crypto.X86_64.SHA.stablePlatform c.cpu := ⟨h.abi,h.platform⟩

example {base} (c : Call base) (out : X86.Cpu) (h : specification.result c out) :
    out.regs.get .rax = status c.info.input ∧
    (∀ setup, reference c.info.input = .ok setup → Settings c.info.layout.out (memory out) setup) ∧
    (∀ p, c.info.sc.protected p → ¬(settings c.info.layout.out).Contains p →
      ¬(stack c.cpu).full.Contains p → (memory out).cells p = (memory c.cpu).cells p) :=
  ⟨h.published.statusEq,h.published.ethlib,h.published.frame⟩

end X86_64

end Crypto.Kzg.TrustedSetupOfBytes
