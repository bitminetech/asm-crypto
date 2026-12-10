import Proofs.BlsFpSubStandardEqual

open Crypto.BlsFpNeg (FieldElement modulus Words ofLE_words)
open Crypto.BlsFp6Mul (fromFp toFp)
open Crypto.BlsFpSub (ethlibReference ethlib_agreement reference)
open EthLib.Base.ByteOrder (ofLE toLE_ofLE toLE)

private theorem fieldBytes (a b result : FieldElement)
    (ha : ofLE a < modulus) (hb : ofLE b < modulus)
    (h : ofLE result = ethlibReference a b) :
    result = toLE 48 (fromFp (toFp (ofLE a) - toFp (ofLE b))) ∧ ofLE result < modulus := by
  refine ⟨?_, ?_⟩
  · change result = toLE 48 (ethlibReference a b)
    rw [← h, toLE_ofLE]
  · rw [h, ethlib_agreement a b ha hb]
    unfold reference
    exact Nat.mod_lt _ (by decide)

namespace Crypto.BlsFpSub.ARM64.Standard.Ambient

open Crypto.ARM64.Imported (InstructionObservation ModeledCPUABI)
open Crypto.Poly1305.ARM64 (ScheduledExecution)
open Crypto.BlsFpNeg.ARM64 (readWords)

example : Crypto.Baseline.Stateless.Equal specification.requirements := bls_fp_sub_standard.equal

example {base} (c : Call base) (env : Environment c) (events : List InstructionObservation)
    (out : Arm64.State) (h : specification.scheduled c env events out) :
    ScheduledExecution (program base) env 0 c.cpu events out := h

example {base} (c : Call base) (out : Arm64.State) (h : specification.result c out) :
    out.readReg64 .x0 = 0 ∧ out.pc = c.cpu.readReg64 .lr ∧ out.status = .Running ∧
    ModeledCPUABI c.cpu out ∧
    let a := (readWords c.cpu.mem (c.cpu.readReg64 .x0)).bytes
    let b := (readWords c.cpu.mem (c.cpu.readReg64 .x1)).bytes
    let result := (readWords out.mem (c.cpu.readReg64 .x2)).bytes
    result = toLE 48 (fromFp (toFp (ofLE a) - toFp (ofLE b))) ∧ ofLE result < modulus := by
  refine ⟨h.status, h.returns, h.live, h.abi, fieldBytes _ _ _ ?_ ?_ ?_⟩
  · simpa only [ofLE_words, leftAddr] using c.leftValid
  · simpa only [ofLE_words, rightAddr] using c.rightValid
  · simpa only [ofLE_words] using h.fieldValue

example {base} (c : Call base) (out : Arm64.State) (h : specification.result c out) :
    ∀ p, (scopeAt base c.cpu).protected p → ¬(scopeAt base c.cpu).exclusive p →
      out.mem.cells p = c.cpu.mem.cells p := h.outside

example {base} (c : Call base) : specification.stepBound c = 38 := rfl

end Crypto.BlsFpSub.ARM64.Standard.Ambient

namespace Crypto.BlsFpSub.RISCV64.Standard.Ambient

open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.SailPort (Machine StateAgrees SystemRegistersAgree)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)
open Crypto.BlsFpSub.RISCV64 (readLimbs)

example : Crypto.Baseline.Stateless.Equal sailTransfer.specification.requirements := bls_fp_sub_standard.equal

example {base} (c : Call base) (env : SailEnvironment c) (events : List (List Access))
    (out : CPU × Machine) (h : sailTransfer.specification.scheduled c env events out) :
    SailRun env.legacy.schedule 0 env.machine c.cpu events out.2 out.1 ∧
      StateAgrees out.2 out.1 ∧ SystemRegistersAgree env.machine out.2 := h.2

example {base} (c : Call base) (out : CPU) (h : specification.result c out) :
    out.reg 10 = 0 ∧ out.pc = c.cpu.reg 1 ∧ out.reg 2 = c.cpu.reg 2 ∧
    let a := (readLimbs c.cpu.mem (c.cpu.reg 10)).bytes
    let b := (readLimbs c.cpu.mem (c.cpu.reg 11)).bytes
    let result := (readLimbs out.mem (c.cpu.reg 12)).bytes
    result = toLE 48 (fromFp (toFp (ofLE a) - toFp (ofLE b))) ∧ ofLE result < modulus := by
  refine ⟨h.status, h.returns, h.saved 2 (by decide), fieldBytes _ _ _ ?_ ?_ ?_⟩
  · simpa only [ofLE_words] using c.leftBound
  · simpa only [ofLE_words] using c.rightBound
  · simpa only [ofLE_words] using h.fieldValue

example {base} (c : Call base) (out : CPU) (h : specification.result c out) :
    ∀ p, (scopeAt base c.cpu).protected p → ¬(scopeAt base c.cpu).exclusive p →
      out.mem.cells p = c.cpu.mem.cells p := h.frame

example {base} (c : Call base) : specification.stepBound c = 101 := by
  change fullCode.length = 101
  decide +kernel

end Crypto.BlsFpSub.RISCV64.Standard.Ambient

namespace Crypto.BlsFpSub.X86_64.Standard.Ambient

open Crypto.X86_64 (Event platformState savedReg)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open X86 (Cpu)

example : Crypto.Baseline.Stateless.Equal specification.requirements := bls_fp_sub_standard.equal

example {base} (c : Call base) (env : c.Environment) (events : List Event)
    (out : Cpu) (h : specification.scheduled c env events out) :
    ScheduledExecution x86Instructions base c.authority env 0 c.cpu events out := h

example {base} (c : Call base) (out : Cpu) (h : specification.result c out) :
    out.regs.get .rax = 0 ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8 ∧ out.ms = none ∧
    (∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧
    platformState out = platformState c.cpu ∧
    let a := (memoryWords c.cpu (c.cpu.regs.get .rdi)).bytes
    let b := (memoryWords c.cpu (c.cpu.regs.get .rsi)).bytes
    let result := (memoryWords out (c.cpu.regs.get .rdx)).bytes
    result = toLE 48 (fromFp (toFp (ofLE a) - toFp (ofLE b))) ∧ ofLE result < modulus := by
  refine ⟨h.status, h.returns, h.stack, h.live, h.regs, h.platform, fieldBytes _ _ _ ?_ ?_ ?_⟩
  · simpa only [ofLE_words, entryInputAddr] using c.leftValid
  · simpa only [ofLE_words, entryRightAddr] using c.rightValid
  · simpa only [ofLE_words] using h.fieldValue

example {base} (c : Call base) (out : Cpu) (h : specification.result c out) :
    ∀ p, (callScope base c.cpu).protected p → ¬(callScope base c.cpu).exclusive p →
      out.mem.read p = c.cpu.mem.read p := h.unchanged

example (cpu : Cpu) : (stackRegion cpu).bytes = 8 := rfl
example {base} (c : Call base) : specification.stepBound c = 53 := by
  change fullCode.length = 53
  decide +kernel

end Crypto.BlsFpSub.X86_64.Standard.Ambient
