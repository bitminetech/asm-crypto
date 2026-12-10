import Proofs.BlsFpAddStandardEqual

open Crypto.BlsFpNeg (Words modulus ofLE_words)
open Crypto.BlsFp6Mul (toFp fromFp)
open EthLib.Base.ByteOrder (ofLE toLE toLE_ofLE)

set_option maxRecDepth 24000

private theorem add_bytes (a b out : Words) (left : a.value < modulus) (right : b.value < modulus)
    (h : out.value = fromFp (toFp (ofLE a.bytes) + toFp (ofLE b.bytes))) :
    out.bytes = toLE 48 (fromFp (toFp (ofLE a.bytes) + toFp (ofLE b.bytes))) ∧
      ofLE out.bytes < modulus := by
  have reduced := Crypto.BlsFpAdd.ethlib_agreement a.bytes b.bytes
    (by simpa only [ofLE_words] using left) (by simpa only [ofLE_words] using right)
  change fromFp (toFp (ofLE a.bytes) + toFp (ofLE b.bytes)) =
    (ofLE a.bytes + ofLE b.bytes) % modulus at reduced
  constructor
  · rw [← h, ← ofLE_words, toLE_ofLE]
  · rw [ofLE_words, h, reduced]
    exact Nat.mod_lt _ (by decide)

namespace Crypto.BlsFpAdd.ARM64.Standard.Ambient

open Crypto.ARM64.Imported (InstructionObservation ModeledCPUABI)
open Crypto.Poly1305.ARM64 (ScheduledExecution)
open Crypto.BlsFpNeg.ARM64 (readWords)

example : Crypto.Baseline.Stateless.Equal specification.requirements := bls_fp_add_standard.equal

example {base} (c : Call base) (env : Environment c) (events : List InstructionObservation)
    (out : Arm64.State) (h : specification.scheduled c env events out) :
    ScheduledExecution (program base) env 0 c.cpu events out := h

example {base} (c : Call base) (out : Arm64.State) (h : specification.result c out) :
    let a := readWords c.cpu.mem (c.cpu.readReg64 .x0)
    let b := readWords c.cpu.mem (c.cpu.readReg64 .x1)
    let result := readWords out.mem (c.cpu.readReg64 .x2)
    out.readReg64 .x0 = 0 ∧ out.pc = c.cpu.readReg64 .lr ∧ out.status = .Running ∧
    ModeledCPUABI c.cpu out ∧
    (result.bytes = toLE 48 (fromFp (toFp (ofLE a.bytes) + toFp (ofLE b.bytes))) ∧
      ofLE result.bytes < modulus) ∧
    (∀ p, (scopeAt base c.cpu).protected p → ¬(scopeAt base c.cpu).exclusive p →
      out.mem.cells p = c.cpu.mem.cells p) := by
  exact ⟨h.status, h.returns, h.live, h.abi, add_bytes _ _ _ c.leftValid c.rightValid h.fieldValue, h.outside⟩

example {base} (c : Call base) : specification.stepBound c = 39 := rfl

end Crypto.BlsFpAdd.ARM64.Standard.Ambient

namespace Crypto.BlsFpAdd.RISCV64.Standard.Ambient

open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.SailPort (Machine StateAgrees SystemRegistersAgree)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)
open Crypto.BlsFpSub.RISCV64 (readLimbs)

example : Crypto.Baseline.Stateless.Equal sailTransfer.specification.requirements := bls_fp_add_standard.equal

example {base} (c : Call base) (env : SailEnvironment c) (events : List (List Access))
    (out : CPU × Machine) (h : sailTransfer.specification.scheduled c env events out) :
    SailRun env.legacy.schedule 0 env.machine c.cpu events out.2 out.1 ∧
      StateAgrees out.2 out.1 ∧ SystemRegistersAgree env.machine out.2 := h.2

example {base} (c : Call base) (out : CPU) (h : specification.result c out) :
    let a := readLimbs c.cpu.mem (c.cpu.reg 10)
    let b := readLimbs c.cpu.mem (c.cpu.reg 11)
    let result := readLimbs out.mem (c.cpu.reg 12)
    out.reg 10 = 0 ∧ out.pc = c.cpu.reg 1 ∧ out.reg 2 = c.cpu.reg 2 ∧
    (∀ r ∈ ([8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] : List (BitVec 5)), out.reg r = c.cpu.reg r) ∧
    (result.bytes = toLE 48 (fromFp (toFp (ofLE a.bytes) + toFp (ofLE b.bytes))) ∧
      ofLE result.bytes < modulus) ∧
    (∀ p, (scopeAt base c.cpu).protected p → ¬(scopeAt base c.cpu).exclusive p →
      out.mem.cells p = c.cpu.mem.cells p) := by
  refine ⟨h.status, h.returns, h.saved 2 (by decide), ?_,
    add_bytes _ _ _ c.leftBound c.rightBound h.fieldValue, h.frame⟩
  intro r hr
  exact h.saved r (by revert r; decide +kernel)

example {base} (c : Call base) : specification.stepBound c = 134 := by
  change fullCode.length = _
  decide +kernel

end Crypto.BlsFpAdd.RISCV64.Standard.Ambient

namespace Crypto.BlsFpAdd.X86_64.Standard.Ambient

open X86 (Cpu)
open Crypto.X86_64 (Event platformState savedReg)
open Crypto.P256.ModAdd.X86_64 (ScheduledExecution)
open Crypto.BlsFpNeg.X86_64 (memoryWords)

example : Crypto.Baseline.Stateless.Equal specification.requirements := bls_fp_add_standard.equal

example {base} (c : Call base) (env : c.Environment) (events : List Event) (out : Cpu)
    (h : specification.scheduled c env events out) :
    ScheduledExecution Crypto.BlsFpAdd.StandardImage.x86Instructions base c.authority env 0 c.cpu events out := h

example {base} (c : Call base) (out : Cpu) (h : specification.result c out) :
    let a := memoryWords c.cpu (c.cpu.regs.get .rdi)
    let b := memoryWords c.cpu (c.cpu.regs.get .rsi)
    let result := memoryWords out (c.cpu.regs.get .rdx)
    out.regs.get .rax = 0 ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8 ∧ out.ms = none ∧
    (∀ r : Fin 6, out.regs.get (savedReg r) = c.cpu.regs.get (savedReg r)) ∧
    platformState out = platformState c.cpu ∧
    (result.bytes = toLE 48 (fromFp (toFp (ofLE a.bytes) + toFp (ofLE b.bytes))) ∧
      ofLE result.bytes < modulus) ∧
    (∀ p, (callScope base c.cpu).protected p → ¬(callScope base c.cpu).exclusive p →
      out.mem.read p = c.cpu.mem.read p) := by
  exact ⟨h.status, h.returns, h.stack, h.live, h.regs, h.platform,
    add_bytes _ _ _ c.leftValid c.rightValid h.fieldValue, h.unchanged⟩

example {base} (c : Call base) : (stackRegion c.cpu).bytes = 8 := rfl

example {base} (c : Call base) : specification.stepBound c = 44 := by
  change fullCode.length = _
  decide +kernel

end Crypto.BlsFpAdd.X86_64.Standard.Ambient
