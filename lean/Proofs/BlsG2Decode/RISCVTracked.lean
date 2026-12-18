import Proofs.BlsG1Decode.RISCVFrames
import Proofs.BlsClearCofactor.RISCVRetirement

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG2Decode.RISCV64

open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (CPU Addr Access MemorySchedule memoryEvent BorrowAgreement)
open Crypto.RISCV64.SailPort
open Crypto.BlsClearCofactor.RISCV64 (Retirement retire_ops)
open Crypto.BlsG1Decode.RISCV64 (Projection NativeRun NoWrite)
open Crypto.BlsFpInverse.RISCV64.Standard (linkInstruction linkStep callEvents)

variable {P Q : Addr → Prop} {env : MemorySchedule P} {tick : Nat}
  {m n k : Machine} {s t u : CPU} {e f : List (List Access)}

/-- A decoder trace retains the typed projection of each scheduled operation.
    The inverse routine's indirect call is an explicit Sail step. -/
inductive Tracked {P : Addr → Prop} (env : MemorySchedule P) :
    Nat → Machine → CPU → List (List Access) → Machine → CPU → Prop where
  | nil (i m s) : Tracked env i m s [] m s
  | ops {α : Type} {project : _ → Option α} {width : α → Nat}
      {apply : α → CPU → CPU} {observe : α → CPU → List Access} {i m s e n t}
      (checked : Projection α project width apply observe)
      (path : OpSchedule project width apply observe env i m s e n t) : Tracked env i m s e n t
  | link (base : Addr) {i m s n}
      (step : stepScalar.run (resumeRAM m (env.advance i s)) = .ok (some linkInstruction) n) :
      Tracked env i m s (callEvents base) n (linkStep (s.write (env.advance i s)))
  | append {i m s e n t f k u} (a : Tracked env i m s e n t) (b : Tracked env (i + e.length) n t f k u) :
      Tracked env i m s (e ++ f) k u

theorem Tracked.retirement (run : Tracked env tick m s e n t) :
    Retirement env tick m s e n t := by
  induction run with
  | nil => exact .nil ..
  | ops _ path => exact retire_ops path
  | link base step => exact .cons step (.inr ⟨rfl, rfl, base, rfl⟩) (.nil ..)
  | append _ _ a b => exact a.append b

theorem Tracked.frame (run : Tracked env tick m s e n t) (p : Addr) (held : P p)
    (clean : ∀ row ∈ e, NoWrite row p) : t.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => rfl
  | ops checked path =>
    have native := NativeRun.segment checked path (.nil ..)
    rw [List.append_nil] at native
    exact native.frame p held clean
  | @link base i m s n step => exact (env.preserves i s p held).symm
  | append a b first last =>
    exact (last (fun r h => clean r (List.mem_append_right _ h))).trans
      (first (fun r h => clean r (List.mem_append_left _ h)))

theorem Tracked.grants (run : Tracked env tick m s e n t) (p : Addr) (held : P p) :
    t.mem.canWrite p 1 = s.mem.canWrite p 1 ∧
      (s.mem.canRead p 1 = true → t.mem.canRead p 1 = true) := by
  induction run with
  | nil => exact ⟨rfl, id⟩
  | ops checked path => exact (NativeRun.segment checked path (.nil ..)).grants p held
  | @link base i m s n step =>
    have window : Crypto.ARM64.Imported.CellsOnRange (env.advance i s) s.mem p 1 := by
      intro j hj
      have zero : j = 0 := by omega
      simpa [zero] using (env.preserves i s p held).symm
    exact ⟨Crypto.ARM64.Imported.canWrite_cells_eq _ _ _ _ window,
      fun h => (Crypto.ARM64.Imported.canRead_cells_eq _ _ _ _ window).trans h⟩
  | append a b first last => exact ⟨last.1.trans first.1, fun h => last.2 (first.2 h)⟩

private theorem shift_ops {α : Type} {project : _ → Option α} {width : α → Nat}
    {apply : α → CPU → CPU} {observe : α → CPU → List Access}
    (run : OpSchedule project width apply observe env tick m s e n t)
    (outer : MemorySchedule Q) (start : Nat) (same : ∀ i, env.advance i = outer.advance (start + i)) :
    OpSchedule project width apply observe outer (start + tick) m s e n t := by
  induction run with
  | nil => exact .nil ..
  | @cons i m next final s out op ast events decoded projection step tail ih =>
    rw [same i] at decoded step ih ⊢
    rw [← Nat.add_assoc] at ih
    exact .cons decoded projection step ih

theorem Tracked.shift (run : Tracked env tick m s e n t) (outer : MemorySchedule Q)
    (start : Nat) (same : ∀ i, env.advance i = outer.advance (start + i)) :
    Tracked outer (start + tick) m s e n t := by
  induction run with
  | nil => exact .nil ..
  | ops checked run => exact .ops checked (shift_ops run outer start same)
  | @link base i m s n step =>
    rw [same i] at step ⊢
    exact .link base step
  | append a b first last =>
    rw [← Nat.add_assoc] at last
    exact .append first last

theorem Tracked.adapt (run : Tracked env tick m s e n t) {other : MemorySchedule Q}
    (same : env.advance = other.advance) : Tracked other tick m s e n t := by
  simpa only [Nat.zero_add] using run.shift other 0 (by intro i; rw [Nat.zero_add, same])

#print axioms Tracked.retirement
#print axioms Tracked.frame
#print axioms Tracked.grants
#print axioms Tracked.shift
#print axioms Tracked.adapt

end Crypto.BlsG2Decode.RISCV64
