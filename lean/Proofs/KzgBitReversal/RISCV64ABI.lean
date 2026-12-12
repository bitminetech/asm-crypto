import Proofs.KzgBitReversal.RISCV64Native

namespace Crypto.KzgBitReversal.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.Poly1305.RISCV64 (Op execute Replay)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Baseline (BorrowScope)

def savedRegs : List Reg :=
  [1#5, 2#5, 3#5, 4#5, 8#5, 9#5, 18#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5]

def callerScratch : List Reg := [5#5, 6#5, 10#5, 13#5, 14#5, 15#5, 16#5, 17#5, 28#5, 29#5, 30#5]

private theorem targets_append {a b : List Op} (one : TargetSubset a callerScratch = true)
    (two : TargetSubset b callerScratch = true) : TargetSubset (a ++ b) callerScratch = true := by
  unfold TargetSubset at one two ⊢
  simp only [List.all_append, one, two, Bool.and_self]

private theorem loop_targets (step finish : List Op) (stepTarget : TargetSubset step callerScratch = true)
    (finishTarget : TargetSubset finish callerScratch = true) (n : Nat) :
    TargetSubset (loopCode step finish n) callerScratch = true := by
  induction n with
  | zero => exact finishTarget
  | succ n ih => exact targets_append stepTarget ih

private theorem exchange_targets (n : Nat) : TargetSubset (exchangeCode n) callerScratch = true := by
  induction n with
  | zero => rfl
  | succ n ih => exact targets_append (by decide +kernel) ih

private theorem visit_targets {bits stride : Nat} (i : Index bits) :
    TargetSubset (visitCode stride i) callerScratch = true := by
  unfold visitCode
  have body : TargetSubset (setupReverse ++ reverseCode bits ++ [paired]) callerScratch = true :=
    targets_append (targets_append (by decide +kernel) (loop_targets _ _ (by decide +kernel)
      (by decide +kernel) bits)) (by decide +kernel)
  apply targets_append body
  split
  · exact targets_append (by decide +kernel) (exchange_targets (stride / 8))
  · rfl

private theorem scan_targets (bits stride n i : Nat) :
    TargetSubset (scanCode bits stride n i) callerScratch = true := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [scanCode]
    split
    · exact targets_append (targets_append (visit_targets _) (by decide +kernel)) (ih (i + 1))
    · rfl

theorem invocation_registers (bits stride : Nat) (s : CPU) (r : Reg) (saved : r ∈ savedRegs) :
    (execute (invocationCode bits stride) s).reg r = s.reg r := by
  refine list_register_frame _ _ _ callerScratch ?_ ?_
  · unfold invocationCode
    apply targets_append _ (by decide +kernel)
    apply targets_append (by decide +kernel)
    split
    · rfl
    · exact targets_append (targets_append (targets_append (by decide +kernel)
        (loop_targets _ _ (by decide +kernel) (by decide +kernel) bits)) (by decide +kernel))
        (scan_targets bits stride _ _)
  · have checked : savedRegs.all (fun saved => !callerScratch.contains saved) = true := by decide +kernel
    have untouched := List.all_eq_true.mp checked r saved
    simpa using untouched

theorem replay_outside {base : Addr} {s t : CPU} {code : List Op} {events : List (List Access)}
    (run : Replay riscvInstructions base s code events t) {scope : BorrowScope}
    (rights : ScopedPermissions scope s.mem) (p : Addr) (outside : ¬scope.exclusive p) :
    t.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => rfl
  | @step s out op tail rest _ allowed _ ih =>
    have unwritable : ((s.mem.perm p).w && !(s.mem.perm p).x) = false := by
      cases h : ((s.mem.perm p).w && !(s.mem.perm p).x)
      · rfl
      · exact (outside (rights.write p h)).elim
    exact (ih (rights.preserved (op.permissions s))).trans (op.protected_cell s p allowed unwritable)

private theorem loop_length (step finish : List Op) (n : Nat) :
    (loopCode step finish n).length = n * step.length + finish.length := by
  induction n with
  | zero => simp [loopCode]
  | succ n ih => simp only [loopCode, List.length_append, ih, Nat.succ_mul]; omega

private theorem exchange_length (n : Nat) : (exchangeCode n).length = 8 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [exchangeCode, List.length_append, ih]
    change 8 + 8 * n = 8 * (n + 1)
    omega

private theorem visit_length {bits : Nat} (stride : Nat) (i : Index bits) :
    (visitCode stride i).length ≤ 10 + 7 * bits + 8 * (stride / 8) := by
  unfold visitCode
  rw [List.length_append, List.length_append, List.length_append, loop_length]
  split
  · rw [List.length_append, exchange_length]
    change 3 + (bits * 7 + 1) + 1 + (5 + 8 * (stride / 8)) ≤ _
    omega
  · change 3 + (bits * 7 + 1) + 1 + 0 ≤ _
    omega

private theorem scan_bound (bits stride n i : Nat) :
    (scanCode bits stride n i).length ≤ n * (12 + 7 * bits + 8 * (stride / 8)) := by
  induction n generalizing i with
  | zero => simp [scanCode]
  | succ n ih =>
    rw [scanCode, Nat.succ_mul]
    split
    · rename_i inside
      rw [List.length_append, List.length_append]
      have body := visit_length stride ⟨i, inside⟩
      have tail := ih (i + 1)
      change (visitCode stride ⟨i, inside⟩).length + 2 + (scanCode bits stride n (i + 1)).length ≤ _
      omega
    · simp

def stepBound (bits stride : Nat) : Nat :=
  9 + bits * 4 + 2 ^ bits * (12 + 7 * bits + 8 * (stride / 8))

theorem invocation_bound (bits stride : Nat) : (invocationCode bits stride).length ≤ stepBound bits stride := by
  unfold invocationCode stepBound
  rw [List.length_append, List.length_append]
  split
  · change 3 ≤ _
    omega
  · simp only [List.length_append, loop_length]
    have body := scan_bound bits stride (2 ^ bits) 0
    change 1 + (2 + (bits * 4 + 2) + 2 + (scanCode bits stride (2 ^ bits) 0).length) + 2 ≤ _
    omega

end Crypto.KzgBitReversal.RISCV64
