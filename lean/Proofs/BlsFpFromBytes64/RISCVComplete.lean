import Proofs.BlsFpFromBytes64.RISCVTrace
import Proofs.BlsFpFromBytes64.RISCVSchedule
import Proofs.AES128CTR.RISCV64RegisterFrame

namespace Crypto.BlsFpFromBytes64.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.Poly1305.RISCV64 (Op execute execute_append)
open Crypto.AES128CTR.RISCV64 (runDecoded run_keeps_register)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

structure NativeResult {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  value : (readWords out.mem (output c.cpu).base).value =
    representative (reference (inputAt c.cpu.mem (input c.cpu).base))
  status : out.reg 10#5 = 0
  pc : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (slotReg i.val) = c.cpu.reg (slotReg i.val)
  platform : out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5
  shared : ∀ p, (scopeAt base c.cpu).protected p → ¬(scopeAt base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

private theorem pure_keeps (s : CPU) (r : Reg) (platform : r = 3#5 ∨ r = 4#5) :
    (returned s).reg r = s.reg r := by
  have core (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU)
      (checked : ops.all (fun op => !(op.target == some r)) = true) :
      (execute ops s).reg r = s.reg r := by
    induction ops generalizing s with
    | nil => rfl
    | cons op rest ih =>
      simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at checked
      change (execute rest (op.step s)).reg r = _
      rw [ih _ checked.2, op.keeps_register s r checked.1]
  have add (s : CPU) : (runDecoded addCode s).reg r = s.reg r := by
    apply run_keeps_register
    have safe : addCode.all (fun op => decide (op.registerTarget ≠ some r)) = true := by
      rcases platform with rfl | rfl <;> decide +kernel
    exact fun op member => of_decide_eq_true (List.all_eq_true.mp safe op member)
  have calcInit : (initialized s).reg r = s.reg r := by
    rw [initialized, core zeroPath, core loadInput, ← capture_effect, core capture] <;>
      rcases platform with rfl | rfl <;> decide +kernel
  have calcCall (i : Stage) (s : CPU) : (entered i s).reg r = s.reg r := by
    have ops : execute (i.arguments ++ [i.call]) s = entered i s := by
      rw [execute_append]
      rfl
    rw [← ops]
    apply core
    rcases platform with rfl | rfl <;> cases i <;> decide +kernel
  have calcMul (s : CPU) : (execute Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode s).reg r = s.reg r := by
    apply core
    rcases platform with rfl | rfl <;> decide +kernel
  rw [returned, ← leave_effect, core leave, afterSum, add, calcCall, afterHigh, calcMul, calcCall,
    afterLow, calcMul, calcCall, calcInit]
  rcases platform with rfl | rfl <;> decide +kernel

set_option maxRecDepth 15000 in
theorem full_execution {base : Addr} (c : Invocation base) :
    Path c.cpu c.cpu (trace c.cpu) (returned c.cpu) ∧ NativeResult c (returned c.cpu) := by
  obtain ⟨front, body⟩ := body_run c
  obtain ⟨tail, finish⟩ := tail_path c front body
  have run : Path c.cpu c.cpu (trace c.cpu) (returned c.cpu) := front.append tail
  have frame := (run.outer_frame c.permissions).2
  have value : (readWords (returned c.cpu).mem (output c.cpu).base).value =
      representative (reference (inputAt c.cpu.mem (input c.cpu).base)) := by
    rw [finish.memory]
    exact body.value
  refine ⟨run, ⟨value, finish.status, finish.pc, finish.stack, finish.frame,
    ⟨pure_keeps c.cpu 3 (.inl rfl), pure_keeps c.cpu 4 (.inr rfl)⟩, ?_⟩⟩
  exact fun p _ notExclusive => frame p notExclusive

theorem borrowed_image {base : Addr} (c : Invocation base) : HoldsImage c.cpu (scopeAt base c.cpu) := by
  refine ⟨?_⟩
  intro i off inside
  have home : i.addr c.cpu = i.address base := congrArg (fun pc => i.address pc) c.pc
  rw [home]
  exact .inl (.inl ⟨i, caller_region_contains_offset _ (c.codeValid i) _ inside⟩)

end Crypto.BlsFpFromBytes64.RISCV64
