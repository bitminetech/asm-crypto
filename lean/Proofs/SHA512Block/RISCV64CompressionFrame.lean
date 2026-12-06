import Proofs.SHA512Block.RISCV64InputSail
import Proofs.SHA512Block.RISCV64ScheduleLoop
import Proofs.SHA512Block.RISCV64RoundLoop

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (Addr CPU Memory Reg)
open Crypto.Poly1305.RISCV64 (Op execute)

private theorem loadWords_keeps (s : CPU) (n : Nat) (r : Reg)
    (keep : inputWordOps.all (preservesReg r) = true) : (loadWords s n).reg r = s.reg r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (runInputWord (loadWords s n)).reg r = _
    rw [← execute_input_word]
    exact (run_reg_kept _ _ _ keep).trans ih

private theorem schedule_keeps (s : CPU) (n : Nat) (r : Reg)
    (keep : scheduleIteration.all (preservesReg r) = true) :
    (runSchedule n s).reg r = s.reg r := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    change (runSchedule n (execute scheduleIteration s)).reg r = _
    exact (ih _).trans (run_reg_kept _ _ _ keep)

private theorem groups_keeps (s : CPU) (n : Nat) (r : Reg)
    (keep : (groupPrefix 8).all (preservesReg r) = true)
    (edge : groupBackEdge.all (preservesReg r) = true) :
    (runGroups n s).reg r = s.reg r := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    let stage := execute (groupPrefix 8) s
    let next := execute groupBackEdge stage
    change (runGroups n next).reg r = _
    exact (ih next).trans ((run_reg_kept _ _ _ edge).trans (run_reg_kept _ _ _ keep))

set_option maxRecDepth 16384 in
theorem input_keeps (s : CPU) (n : Nat) :
    (loadWords s n).reg 2#5 = s.reg 2#5 ∧ (loadWords s n).reg 10#5 = s.reg 10#5 ∧
      (loadWords s n).reg 12#5 = s.reg 12#5 ∧ (loadWords s n).reg 1#5 = s.reg 1#5 :=
  ⟨loadWords_keeps _ _ _ (by decide +kernel), loadWords_keeps _ _ _ (by decide +kernel),
    loadWords_keeps _ _ _ (by decide +kernel), loadWords_keeps _ _ _ (by decide +kernel)⟩

set_option maxRecDepth 16384 in
theorem schedule_keeps_call (s : CPU) (n : Nat) :
    (runSchedule n s).reg 2#5 = s.reg 2#5 ∧ (runSchedule n s).reg 10#5 = s.reg 10#5 ∧
      (runSchedule n s).reg 12#5 = s.reg 12#5 ∧ (runSchedule n s).reg 1#5 = s.reg 1#5 :=
  ⟨schedule_keeps _ _ _ (by decide +kernel), schedule_keeps _ _ _ (by decide +kernel),
    schedule_keeps _ _ _ (by decide +kernel), schedule_keeps _ _ _ (by decide +kernel)⟩

set_option maxRecDepth 16384 in
theorem rounds_keep_call (s : CPU) (n : Nat) :
    (runGroups n s).reg 2#5 = s.reg 2#5 ∧ (runGroups n s).reg 10#5 = s.reg 10#5 ∧
      (runGroups n s).reg 12#5 = s.reg 12#5 ∧ (runGroups n s).reg 1#5 = s.reg 1#5 :=
  ⟨groups_keeps _ _ _ (by decide +kernel) (by decide +kernel),
    groups_keeps _ _ _ (by decide +kernel) (by decide +kernel),
    groups_keeps _ _ _ (by decide +kernel) (by decide +kernel),
    groups_keeps _ _ _ (by decide +kernel) (by decide +kernel)⟩

end Crypto.SHA512Block.RISCV64
