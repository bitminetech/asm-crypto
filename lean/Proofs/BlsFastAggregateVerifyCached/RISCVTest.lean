import Proofs.BlsFastAggregateVerifyCached.RISCVZero

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64.Scan

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.AES128CTR.RISCV64 (Op runDecoded observations)
open Crypto.BlsCoreVerifyPoint.RISCV64 (scalar)
open Crypto.BlsG1Double.RISCV64 (loop testCycle scan_loop complete_scan)
open Crypto.BlsFpNeg.ARM64 (readWords)


open Crypto.RISCV64 (reg_put reg_advance reg_zero)
theorem stable_cycle (s : CPU) :
    Shift.Stable s (execute testCycle s) ∧ (execute testCycle s).reg 2#5 = s.reg 2#5 := by
  have keep (r : Crypto.RISCV64.Reg)
      (h : bodyCode.all (fun op => decide (op.registerTarget ≠ some r)) = true) :
      (execute testCycle s).reg r = s.reg r := by
    rw [← Crypto.AES128CTR.RISCV64.run_core]
    apply Crypto.AES128CTR.RISCV64.run_keeps_register
    exact fun op hit => of_decide_eq_true (List.all_eq_true.mp h op hit)
  exact ⟨⟨keep 9#5 (by decide +kernel),
    keep 18#5 (by decide +kernel),
    keep 19#5 (by decide +kernel),
    keep 20#5 (by decide +kernel),
    keep 21#5 (by decide +kernel),
    keep 22#5 (by decide +kernel),
    keep 23#5 (by decide +kernel),
    keep 24#5 (by decide +kernel),
    keep 3#5 (by decide +kernel),
    keep 4#5 (by decide +kernel)⟩,keep 2#5 (by decide +kernel)⟩

theorem stable_loop (s : CPU) (n : Nat) :
    Shift.Stable s (loop testCycle n (prepared s)) ∧ (loop testCycle n (prepared s)).reg 2#5 = s.reg 2#5 := by
  induction n with
  | zero => exact ⟨(start s).2.2.2.2.2.2,(start s).2.2.2.2.2.1⟩
  | succ n ih =>
    have step := stable_cycle (loop testCycle n (prepared s))
    exact ⟨ih.1.trans step.1,step.2.trans ih.2⟩

structure Result (s t : CPU) : Prop where
  pc : t.pc = s.pc + if (readWords s.mem (s.reg 2#5+96#64)).value == 0 then 42#64 else 28#64
  sp : t.reg 2#5 = s.reg 2#5
  stable : Shift.Stable s t
  mem : t.mem = s.mem

theorem finish_result (s t : CPU)
    (acc : t.reg 5#5 = (readWords s.mem (s.reg 2#5+96#64)).orReduce)
    (pc : t.pc = s.pc+24#64) (mem : t.mem = s.mem)
    (stable : Shift.Stable s t) (sp : t.reg 2#5 = s.reg 2#5) :
    Result s (runDecoded tailCode t) := by
  rw [final_step]
  refine ⟨?_,sp,stable,mem⟩
  have red (w : Crypto.BlsFpNeg.Words) : w.orReduce = 0#64 ↔ w.value = 0 := zero_reduce w
  simp only [acc,pc,beq_iff_eq,red]
  split <;> rw [BitVec.add_assoc] <;> rfl

theorem result (s : CPU) : Result s (tested s) :=
  finish_result s (scanned s) (scan_result s).1 (scan_result s).2.1 (scan_result s).2.2
    (stable_loop s 6).1 (stable_loop s 6).2

#print axioms finish_result
#print axioms stable_cycle
#print axioms stable_loop
#print axioms result

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Scan
