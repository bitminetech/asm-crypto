import Proofs.BlsMiller.Stack
import Proofs.BlsMiller.MemoryPlan

set_option autoImplicit false
namespace Crypto.BlsMiller

open Crypto.Baseline (Region)
open Crypto.BlsFp12Conjugate (slice slice_inside slice_valid slices_disjoint)
open Crypto.Poly1305 (Word)

/-- Spills occupy the top end of each wrapper's stack frame. The
    register save area is live across all field operations. -/
def saves (l : Layout) (own size : Nat) : Region :=
  slice (l.stack own) (l.spill.bytes + (own - size)) size

structure Partition (l : Layout) (own size : Nat) : Prop extends Geometry l own where
  nonempty : 0 < size
  afterWork : (l.bank .work).bytes + size ≤ own

variable {l : Layout} {own size : Nat}

private theorem amount (h : Partition l own size) :
    l.spill.bytes + (own - size) + size ≤ (l.stack own).bytes := by
  have := h.afterWork
  change _ ≤ l.spill.bytes + own
  omega

theorem Partition.valid (h : Partition l own size) (e : Extents l own) : (saves l own size).Valid :=
  slice_valid _ _ _ e.stack (amount h) h.nonempty

theorem Partition.inside (h : Partition l own size) (e : Extents l own) (p : Word) :
    (saves l own size).Contains p → (l.stack own).Contains p :=
  slice_inside _ _ _ e.stack (amount h) h.nonempty p

theorem Partition.child (h : Partition l own size) (e : Extents l own) :
    l.spill.Disjoint (saves l own size) := by
  have sep := slices_disjoint _ 0 l.spill.bytes (l.spill.bytes + (own - size)) size e.stack
    (by omega) (amount h) h.positive h.nonempty
  rw [← h.toGeometry.spill] at sep
  exact sep

theorem Partition.bank (h : Partition l own size) (e : Extents l own) (b : Bank) :
    (l.bank b).Disjoint (saves l own size) := by
  by_cases eq : b = .work
  · subst b
    have := h.afterWork
    have positive : 0 < (l.bank .work).bytes := by
      cases k : l.addition <;> simp [Layout.bank, k]
    have sep := slices_disjoint _ l.spill.bytes (l.bank .work).bytes (l.spill.bytes + (own - size))
      size e.stack (by omega) (amount h) positive h.nonempty
    rw [← h.toGeometry.work] at sep
    exact sep
  · exact fun p hit => e.stackBank b eq p ⟨h.inside e p hit.2, hit.1⟩

theorem PlanExecution.keeps_saves {m n : Arm64.Memory} {ops : List Stage}
    (steps : PlanExecution l ops m n) (h : Partition l own size) (e : Extents l own)
    (p : Word) (hit : (saves l own size).Contains p) : n.cells p = m.cells p :=
  steps.outside (h.toGeometry.valid e) p (fun a => h.child e p ⟨a, hit⟩)
    (fun b _ a => h.bank e b p ⟨a, hit⟩)

#print axioms Partition.valid
#print axioms Partition.inside
#print axioms Partition.child
#print axioms Partition.bank
#print axioms PlanExecution.keeps_saves

end Crypto.BlsMiller
