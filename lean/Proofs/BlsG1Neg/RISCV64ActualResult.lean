import Proofs.BlsG1Neg.RISCV64ActualSail
import Proofs.BlsG1Neg.RISCV64ActualValue

namespace Crypto.BlsG1Neg.RISCV64Actual
open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg BorrowAgreement)
open Crypto.BlsG1Neg.ARM64 (pointAt coordinate coordinate_valid coordinate_inside words_from_cells)

structure Result {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  reference : Crypto.BlsG1Neg.Result (pointAt c.cpu.mem (source c.cpu)) (pointAt out.mem (destination c.cpu))
  status : out.reg 10#5 = 0#64
  stack : out.reg 2#5 = c.cpu.reg 2#5
  returns : out.pc = c.cpu.reg 1#5
  saved : ∀ i : Fin 13, out.reg (savedReg i) = c.cpu.reg (savedReg i)
  unchanged : ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

theorem native_result {base : Addr} (c : Invocation base) : Result c (complete c.cpu) := by
  exact ⟨c.serialValue, c.finished.1, c.finished.2.1, c.finished.2.2.1,
    c.finished.2.2.2.1, fun p _ outside => c.serialFrame outside⟩

private theorem point_agrees {base : Addr} {c : Invocation base} {s out : CPU}
    (same : BorrowAgreement (scope base c.cpu).protected s out) :
    pointAt s.mem (destination c.cpu) = pointAt out.mem (destination c.cpu) := by
  have coordinateSame (i : Fin 3) := words_from_cells (m := s.mem) (n := out.mem)
    (coordinate_valid c.outputExtent i)
    (fun p h => same.memory p (.inr (.inl (coordinate_inside c.outputExtent i h))))
  unfold pointAt
  rw [coordinateSame 0, coordinateSame 1, coordinateSame 2]

theorem transport_result {base : Addr} {c : Invocation base} {s out : CPU}
    (same : BorrowAgreement (scope base c.cpu).protected s out) (serial : Result c s) :
    Result c out := by
  have regs (r : Reg) : out.reg r = s.reg r := by simp only [CPU.reg, same.registers]
  refine ⟨?_, (regs _).trans serial.status, (regs _).trans serial.stack, same.pc.symm.trans serial.returns,
    fun i => (regs _).trans (serial.saved i), ?_⟩
  · have reference := serial.reference
    rw [point_agrees (c := c) same] at reference
    exact reference
  · exact fun p owned separate => (same.memory p owned).symm.trans (serial.unchanged p owned separate)

end Crypto.BlsG1Neg.RISCV64Actual
