import Proofs.BlsG1Neg.RISCV64ActualSail
import Proofs.BlsG1Neg.RISCV64ActualValue

namespace Crypto.BlsG1Neg.RISCV64Actual
open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg BorrowAgreement)
open Crypto.BlsG1Neg.ARM64 (pointAt coordinate coordinate_valid coordinate_inside words_from_cells)

open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add.RISCV64 (execute_append)
open Crypto.BlsFpNeg.RISCV64.Standard.Actual (fullCode)

private def serialCode : List Op := wrapperPrefix ++ [call] ++ fullCode ++ afterCall

private theorem serialCode_effect (s : CPU) : execute serialCode s = complete s := by
  simp only [serialCode, execute_append, prefix_effect]
  rfl

private theorem execute_keeps (ops : List Op) (s : CPU) (r : Reg)
    (safe : ops.all (fun op => op.target != some r) = true) : (execute ops s).reg r = s.reg r := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih =>
    obtain ⟨head, rest⟩ := Bool.and_eq_true_iff.mp safe
    exact (ih (op.step s) rest).trans (op.keeps_register s r (bne_iff_ne.mp head))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem serial_saved {base : Addr} (c : Invocation base) (i : Fin 13) :
    (complete c.cpu).reg (savedReg i) = c.cpu.reg (savedReg i) := by
  obtain ⟨i, bound⟩ := i
  have restored := c.finished.2.2.2.1
  have quiet (r : Reg) (safe : serialCode.all (fun op => op.target != some r) = true) :
      (complete c.cpu).reg r = c.cpu.reg r := by
    rw [← serialCode_effect]
    exact execute_keeps _ _ _ safe
  interval_cases i
  · exact restored 0
  · exact quiet 8 (by decide +kernel)
  · exact restored 1
  · exact restored 2
  · exact quiet 19 (by decide +kernel)
  · exact quiet 20 (by decide +kernel)
  · exact quiet 21 (by decide +kernel)
  · exact quiet 22 (by decide +kernel)
  · exact quiet 23 (by decide +kernel)
  · exact quiet 24 (by decide +kernel)
  · exact quiet 25 (by decide +kernel)
  · exact quiet 26 (by decide +kernel)
  · exact quiet 27 (by decide +kernel)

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
    serial_saved c, fun p _ outside => c.serialFrame outside⟩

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
