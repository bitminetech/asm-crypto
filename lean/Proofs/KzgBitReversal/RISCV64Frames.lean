import Proofs.KzgBitReversal.RISCV64Setup
import Proofs.KzgBitReversal.RISCV64ExchangeLoop

namespace Crypto.KzgBitReversal.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add.RISCV64 (execute_append)

def TargetSubset (code : List Op) (targets : List Reg) : Bool :=
  code.all fun op => match op.target with
    | none => true
    | some r => targets.contains r

theorem list_register_frame (code : List Op) (s : CPU) (r : Reg) (targets : List Reg)
    (targetBound : TargetSubset code targets = true) (kept : r ∉ targets) :
    (execute code s).reg r = s.reg r := by
  apply execute_keeps_register
  intro op present wrote
  have safe := List.all_eq_true.mp targetBound op present
  rw [wrote] at safe
  exact kept (List.contains_iff_mem.mp safe)

theorem repeat_frame (n : Nat) (s : CPU) (step finish : CPU → CPU) (r : Reg)
    (stepKeeps : ∀ s, (step s).reg r = s.reg r) (finishKeeps : ∀ s, (finish s).reg r = s.reg r) :
    (repeatReverse step finish n s).reg r = s.reg r := by
  induction n generalizing s with
  | zero => exact finishKeeps s
  | succ n ih => exact (ih (step s)).trans (stepKeeps s)

theorem log_register_frame (n : Nat) (s : CPU) (r : Reg)
    (kept : r ≠ 5#5 ∧ r ≠ 6#5) : (runLog n s).reg r = s.reg r := by
  have outside : r ∉ ([5#5, 6#5] : List Reg) := by simpa [kept.1, kept.2]
  exact repeat_frame n s _ _ r
    (fun t => list_register_frame logStep t r _ (by decide +kernel) outside)
    (fun t => list_register_frame logFinish t r _ (by decide +kernel) outside)

theorem reverse_register_frame (n : Nat) (s : CPU) (r : Reg)
    (kept : r ≠ 6#5 ∧ r ≠ 15#5 ∧ r ≠ 16#5 ∧ r ≠ 17#5) :
    (runReverse n s).reg r = s.reg r := by
  have outside : r ∉ ([6#5, 15#5, 16#5, 17#5] : List Reg) := by
    simpa [kept.1, kept.2.1, kept.2.2.1, kept.2.2.2]
  exact repeat_frame n s _ _ r
    (fun t => list_register_frame reverseStep t r _ (by decide +kernel) outside)
    (fun t => list_register_frame reverseFinish t r _ (by decide +kernel) outside)

theorem setup_reverse_frame (s : CPU) (r : Reg) (kept : r ≠ 15#5 ∧ r ≠ 16#5 ∧ r ≠ 17#5) :
    (execute setupReverse s).reg r = s.reg r :=
  list_register_frame setupReverse s r [15#5, 16#5, 17#5] (by decide +kernel)
    (by simpa [kept.1, kept.2.1, kept.2.2])

theorem address_register_frame (s : CPU) (r : Reg) (kept : r ≠ 15#5 ∧ r ≠ 16#5 ∧ r ≠ 28#5) :
    (execute addresses s).reg r = s.reg r :=
  list_register_frame addresses s r [15#5, 16#5, 28#5] (by decide +kernel)
    (by simpa [kept.1, kept.2.1, kept.2.2])

theorem advance_register_frame (s : CPU) (r : Reg) (kept : r ≠ 14#5) :
    (execute advance s).reg r = s.reg r :=
  list_register_frame advance s r [14#5] (by decide +kernel) (by simpa using kept)

end Crypto.KzgBitReversal.RISCV64
