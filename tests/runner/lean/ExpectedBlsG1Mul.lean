import Proofs.BlsG1MulEqual

set_option autoImplicit false

open Crypto.Baseline
open Crypto.BlsG1Double (decode readPoint)
open EthLib.Cryptography.Bls (G1)

namespace CheckArm
open Arm64 Crypto.BlsG1Mul.ARM64.Standard Crypto.ARM64.Imported
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline

example : Stateless.Equal ambient.requirements := ambient.equal

example {base : BitVec 64} (c : AmbientCall base) (env : c.Environment) (events : List InstructionObservation) (out : State) :
    ambientSpecification.scheduled c env events out ↔
      Crypto.ARM64.Linked.LinkedSchedule (fun i : Image => i.program base) env 0 c.cpu events out := Iff.rfl

example {base : BitVec 64} (c : AmbientCall base) (out : State) (h : AmbientResult c out) :
    G1.projectiveEq (decode (readPoint out.mem (c.cpu.readReg64 .x2)))
      (G1.mulNat (decode (readPoint c.cpu.mem (c.cpu.readReg64 .x0)))
        (readLimbs c.cpu.mem (c.cpu.readReg64 .x1)).value) = true ∧
    out.readReg64 .x0 = 0#64 ∧
    Crypto.BlsG1Double.ARM64.ReturnFacts c.cpu out ∧
    Crypto.AES128CTR.ARM64.RegisterFrame Crypto.BlsG1Double.ARM64.protectedRegister c.cpu out ∧
    (∀ p, (scopeAt base c.cpu).protected p → ¬(scopeAt base c.cpu).exclusive p →
      out.mem.cells p = c.cpu.mem.cells p) :=
  ⟨h.projective, h.status, h.caller, h.platform, h.frame⟩

example {base : BitVec 64} (c : AmbientCall base) (env : c.Environment) :
    ∃ out events, Crypto.ARM64.Linked.LinkedSchedule (fun i : Image => i.program base) env 0 c.cpu events out ∧
      events.length ≤ stepsBound ∧ AmbientResult c out ∧
      ∀ e ∈ events, CallAccess (scopeAt base c.cpu) (observedAccessEvent e) := by
  obtain ⟨out, events, run, len, result, rights⟩ := ambient.equal.referenceAndSafety c env
  exact ⟨out, events, run, len, result, fun e he => rights e he _ (List.mem_singleton.mpr rfl)⟩

end CheckArm

namespace CheckRiscv
open Crypto.RISCV64 (CPU Access memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

example : Stateless.Equal ambient.requirements := ambient.equal

example {base : BitVec 64} (c : Call base) (env : c.Environment) (events : List (List Access)) (out : CPU) :
    specification.scheduled c env events out ↔
      ∃ final, SailRun env.schedule 0 env.machine c.cpu events final out ∧
        StateAgrees final out ∧ SystemRegistersAgree env.machine final := Iff.rfl

example (entry out : CPU) (h : AmbientResult entry out (nativeInput entry)) :
    G1.projectiveEq (decode (readPoint out.mem (entry.reg 12#5)))
      (G1.mulNat (decode (readPoint entry.mem (entry.reg 10#5)))
        (readLimbs entry.mem (entry.reg 11#5)).value) = true ∧
    out.reg 10#5 = 0#64 ∧ Crypto.BlsG1Double.RISCV64.ReturnFacts entry out ∧
    (out.reg 3#5 = entry.reg 3#5 ∧ out.reg 4#5 = entry.reg 4#5) ∧
    (∀ p, (scopeAt entry).protected p → ¬(entryStack entry).Contains p →
      ¬(Crypto.BlsG1Double.pointRegion (entry.reg 12#5)).Contains p → out.mem.cells p = entry.mem.cells p) :=
  ⟨h.mathematical, h.status, h.returns, h.platform, h.frame⟩

example {base : BitVec 64} (c : Call base) (env : c.Environment) :
    ∃ out events, Execution c env events out ∧ events.length ≤ traceCount ∧
      AmbientResult c.cpu out (nativeInput c.cpu) ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (scopeAt c.cpu) (memoryEvent a) := by
  obtain ⟨out, events, run, len, result, rights⟩ := ambient.equal.referenceAndSafety c env
  exact ⟨out, events, run, len, result, fun e he a ha => rights e he _ (List.mem_map.mpr ⟨a, ha, rfl⟩)⟩

end CheckRiscv

namespace CheckX86
open X86
open Crypto.X86_64 (byteView Environment Event ReportedAccess platformState savedReg)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.BlsG1Mul.Standard.X86_64

example : Stateless.Equal ambient.requirements := ambient.equal

example {base : Val} (c : Call base) (env : Environment (scopeAt base c.cpu)) (events : List Event) (out : Cpu) :
    specification.scheduled c env events out ↔
      LinkedSchedule (family base) c.authority env 0 c.cpu events out := Iff.rfl

example {base : Val} (c : Call base) (out : Cpu) (h : AmbientResult c out) :
    G1.projectiveEq (decode (readPoint (byteView out.mem) (c.cpu.regs.get .rdx)))
      (G1.mulNat (decode (readPoint (byteView c.cpu.mem) (c.cpu.regs.get .rdi)))
        (readLimbs c.cpu.mem (c.cpu.regs.get .rsi)).value) = true ∧
    out.regs.get .rax = 0#64 ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    (∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧
    platformState out = platformState c.cpu ∧
    (∀ p, (scopeAt base c.cpu).protected p → ¬(scopeAt base c.cpu).exclusive p →
      out.mem.read p = c.cpu.mem.read p) :=
  ⟨h.projective, h.status, h.rip, h.stack, h.saved, h.platform, h.frame⟩

example {base : Val} (c : Call base) (env : Environment (scopeAt base c.cpu)) :
    ∃ out events, LinkedSchedule (family base) c.authority env 0 c.cpu events out ∧
      events.length ≤ traceBound ∧ AmbientResult c out ∧
      ∀ e ∈ events, CallAccess (scopeAt base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨out, events, run, len, result, rights⟩ := ambient.equal.referenceAndSafety c env
  exact ⟨out, events, run, len, result, fun e he => rights e he _ (List.mem_singleton.mpr rfl)⟩

end CheckX86

namespace CheckADX
open X86
open Crypto.X86_64 (byteView Environment Event ReportedAccess platformState savedReg)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.BlsG1Mul.Standard.X86_64.ADX

example : Stateless.Equal ambient.requirements := ambient.equal

example {base : Val} (c : Call base) (env : Environment (scopeAt base c.cpu)) (events : List Event) (out : Cpu) :
    specification.scheduled c env events out ↔
      LinkedSchedule (family base) c.authority env 0 c.cpu events out := Iff.rfl

example {base : Val} (c : Call base) (out : Cpu) (h : AmbientResult c out) :
    G1.projectiveEq (decode (readPoint (byteView out.mem) (c.cpu.regs.get .rdx)))
      (G1.mulNat (decode (readPoint (byteView c.cpu.mem) (c.cpu.regs.get .rdi)))
        (readLimbs c.cpu.mem (c.cpu.regs.get .rsi)).value) = true ∧
    out.regs.get .rax = 0#64 ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    (∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧
    platformState out = platformState c.cpu ∧
    (∀ p, (scopeAt base c.cpu).protected p → ¬(scopeAt base c.cpu).exclusive p →
      out.mem.read p = c.cpu.mem.read p) :=
  ⟨h.projective, h.status, h.rip, h.stack, h.saved, h.platform, h.frame⟩

example {base : Val} (c : Call base) (env : Environment (scopeAt base c.cpu)) :
    ∃ out events, LinkedSchedule (family base) c.authority env 0 c.cpu events out ∧
      events.length ≤ traceBound ∧ AmbientResult c out ∧
      ∀ e ∈ events, CallAccess (scopeAt base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨out, events, run, len, result, rights⟩ := ambient.equal.referenceAndSafety c env
  exact ⟨out, events, run, len, result, fun e he => rights e he _ (List.mem_singleton.mpr rfl)⟩

end CheckADX
