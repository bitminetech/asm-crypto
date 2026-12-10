import Proofs.BlsFpMulStandardEqual

open Crypto.Baseline (BorrowScope Region)
open Crypto.BlsFpMul (ethlibBytes ethlib_agreement referenceValue referenceBytes)

set_option maxRecDepth 24000
open Crypto.BlsFpNeg (FieldElement modulus)
open Crypto.BlsFp6Mul (fromFp toFp)
open EthLib.Base.ByteOrder (ofLE ofLE_toLE toLE)

private theorem canonical (a b : FieldElement) : ofLE (ethlibBytes a b) < modulus := by
  have positive : 0 < modulus := by decide
  have bounded : referenceValue (ofLE a) (ofLE b) < modulus := Nat.mod_lt _ positive
  rw [ethlib_agreement, referenceBytes, ofLE_toLE, Nat.mod_eq_of_lt]
  · exact bounded
  · exact bounded.trans (by decide : modulus < 256 ^ 48)

namespace Crypto.BlsFpMul.ARM64.StandardCall.Ambient

open Crypto.BlsFpMul.ARM64.StandardCall

example : Crypto.Baseline.Stateless.Equal specification.requirements :=
  bls_fp_mul_standard.equal


open Crypto.ARM64.Imported (InstructionObservation ModeledCPUABI observedAccessEvent)
open Crypto.Poly1305.ARM64 (ScheduledExecution)

example {base} (c : Call base) (env : CallEnvironment c) (events : List InstructionObservation)
    (out : Arm64.State) (h : specification.scheduled c env events out) :
    ScheduledExecution (StandardPublic.program base) env 0 c.cpu events out := h

example {base} (c : Call base) (out : Arm64.State) (h : specification.result c out) :
    out.readReg64 .x0 = 0 ∧ out.pc = c.cpu.readReg64 .lr ∧ ModeledCPUABI c.cpu out ∧
    let a := (tableInput c.cpu.mem (leftAddr c.cpu)).bytes
    let b := (tableInput c.cpu.mem (rightAddr c.cpu)).bytes
    let result := (tableInput out.mem (resultAddr c.cpu)).bytes
    result = toLE 48 (fromFp (toFp (ofLE a) * toFp (ofLE b))) ∧ ofLE result < modulus := by
  exact ⟨h.resultStatus, h.returns, h.abi, h.fieldValue, h.fieldValue ▸ canonical _ _⟩


example {base} (c : Call base) (out : Arm64.State) (h : specification.result c out) :
    ∀ p, (mulScope base c.cpu).protected p → ¬(mulScope base c.cpu).exclusive p →
      out.mem.cells p = c.cpu.mem.cells p :=
  fun p held outside => h.outside p held (fun hit => outside (Or.inl hit)) (fun hit => outside (Or.inr hit))

example {base} (c : Call base) : (stackRegion c.cpu).bytes = 32 := rfl
example {base} (c : Call base) : specification.stepBound c = 456 := rfl

end Crypto.BlsFpMul.ARM64.StandardCall.Ambient

namespace Crypto.BlsFpMul.RISCV64.StandardCall.Ambient

open Crypto.BlsFpMul.RISCV64.StandardCall

example : Crypto.Baseline.Stateless.Equal sailTransfer.specification.requirements :=
  bls_fp_mul_standard.equal


open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.SailPort (Machine OpSchedule StateAgrees SystemRegistersAgree polyInstruction)
open Crypto.Poly1305.RISCV64 (Op)
open Crypto.Kzg.FrMul.RISCV64 (stackRegion)
open Crypto.BlsFpMul.RISCV64 (readLimbs)

example {base} (c : Call base) (env : SailEnvironment c) (events : List (List Access))
    (out : CPU × Machine) (h : sailTransfer.specification.scheduled c env events out) :
    OpSchedule polyInstruction Op.width Op.step Op.accesses env.legacy.schedule 0 env.machine
      c.cpu events out.2 out.1 ∧ StateAgrees out.2 out.1 ∧ SystemRegistersAgree env.machine out.2 := h.2

example {base} (c : Call base) (out : CPU) (h : specification.result c out) :
    out.reg 10 = 0 ∧ out.pc = c.cpu.reg 1 ∧ out.reg 2 = c.cpu.reg 2 ∧
    let a := encoded (readLimbs c.cpu.mem (leftRegion c.cpu).base)
    let b := encoded (readLimbs c.cpu.mem (rightRegion c.cpu).base)
    let result := encoded (readLimbs out.mem (resultRegion c.cpu).base)
    result = toLE 48 (fromFp (toFp (ofLE a) * toFp (ofLE b))) ∧ ofLE result < modulus := by
  exact ⟨h.status, h.pc, h.stack, h.output, h.output ▸ canonical _ _⟩


example {base} (c : Call base) (out : CPU) (h : specification.result c out) :
    ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →
      out.mem.cells p = c.cpu.mem.cells p :=
  fun p held outside => h.frame p held (fun hit => outside (Or.inr hit)) (fun hit => outside (Or.inl hit))

example {base} (c : Call base) : (stackRegion c.cpu).bytes = 80 := rfl
example {base} (c : Call base) : specification.stepBound c = 818 := by
  change stagedCode.length = 818
  decide +kernel

end Crypto.BlsFpMul.RISCV64.StandardCall.Ambient

namespace Crypto.BlsFpMul.X86_64.StandardCall.Ambient

open Crypto.BlsFpMul.X86_64.StandardCall

example : Crypto.Baseline.Stateless.Equal specification.requirements :=
  bls_fp_mul_standard.equal


open X86 (Cpu)
open Crypto.X86_64 (Event platformState savedReg)

example {base} (c : Call base) (env : c.Environment) (events : List Event) (out : Cpu)
    (h : specification.scheduled c env events out) :
    ScheduledExecution base c.authority env 0 c.cpu events out := h

example {base} (c : Call base) (out : Cpu) (h : specification.result c out) :
    out.regs.get .rax = 0 ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8 ∧
    (∀ r : Fin 6, out.regs.get (savedReg r) = c.cpu.regs.get (savedReg r)) ∧
    platformState out = platformState c.cpu ∧
    let a := encoded (readLimbs c.cpu.mem (leftRegion c.cpu).base)
    let b := encoded (readLimbs c.cpu.mem (rightRegion c.cpu).base)
    let result := encoded (readLimbs out.mem (resultRegion c.cpu).base)
    result = toLE 48 (fromFp (toFp (ofLE a) * toFp (ofLE b))) ∧ ofLE result < modulus := by
  exact ⟨h.status, h.pc, h.stack, h.callee, h.platform, h.result, h.result ▸ canonical _ _⟩


example {base} (c : Call base) (out : Cpu) (h : specification.result c out) :
    ∀ p, (callScope base c.cpu).protected p → ¬(callScope base c.cpu).exclusive p →
      out.mem.read p = c.cpu.mem.read p :=
  fun p held outside => h.frame p held (fun hit => outside (Or.inl hit)) (fun hit => outside (Or.inr hit))

example {base} (c : Call base) : (stackRegion c.cpu).bytes = 64 := rfl
example {base} (c : Call base) : specification.stepBound c = 611 := by
  change stagedCode.length = 611
  decide +kernel

end Crypto.BlsFpMul.X86_64.StandardCall.Ambient

namespace Crypto.BlsFpMul.X86_64.ADX.Ambient

open Crypto.BlsFpMul.X86_64.ADX

example : Crypto.Baseline.Stateless.Equal specification.requirements :=
  bls_fp_mul_standard.equal


open X86 (Cpu)
open Crypto.X86_64 (Event platformState savedReg)

example {base} (c : Call base) (env : c.Environment) (events : List Event) (out : Cpu)
    (h : specification.scheduled c env events out) :
    ScheduledExecution base c.authority env 0 c.cpu events out := h

example {base} (c : Call base) (out : Cpu) (h : specification.result c out) :
    out.regs.get .rax = 0 ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8 ∧
    (∀ r : Fin 6, out.regs.get (savedReg r) = c.cpu.regs.get (savedReg r)) ∧
    platformState out = platformState c.cpu ∧
    let a := encoded (readLimbs c.cpu.mem (leftRegion c.cpu).base)
    let b := encoded (readLimbs c.cpu.mem (rightRegion c.cpu).base)
    let result := encoded (readLimbs out.mem (resultRegion c.cpu).base)
    result = toLE 48 (fromFp (toFp (ofLE a) * toFp (ofLE b))) ∧ ofLE result < modulus := by
  exact ⟨h.status, h.pc, h.stack, h.callee, h.platform, h.result, h.result ▸ canonical _ _⟩


example {base} (c : Call base) (out : Cpu) (h : specification.result c out) :
    ∀ p, (callScope base c.cpu).protected p → ¬(callScope base c.cpu).exclusive p →
      out.mem.read p = c.cpu.mem.read p :=
  fun p held outside => h.frame p held (fun hit => outside (Or.inl hit)) (fun hit => outside (Or.inr hit))

example {base} (c : Call base) : (stackRegion c.cpu).bytes = 64 := rfl
example {base} (c : Call base) : specification.stepBound c = 389 := by
  change stagedCode.length = 389
  decide +kernel

end Crypto.BlsFpMul.X86_64.ADX.Ambient
