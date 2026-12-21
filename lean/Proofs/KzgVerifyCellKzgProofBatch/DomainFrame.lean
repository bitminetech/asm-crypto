import Proofs.KzgVerifyCellKzgProofBatch.DomainResult
import Proofs.KzgVerifyCellKzgProofBatch.LinearColumns

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Shifts
open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.HMACSHA256 (stackRegion)
open BatchImages.Workspace (Usable)
open Table (Room)

def domain (l : Layout) := RootsOfUnity.outputRegion (l.work + 8) 8192

variable {v : Input} {l : Layout} {k : Stack} {s t : Arm64.Memory}

theorem usable (r : Room l v k) : Usable (l.scratch v) 0 262144 := by
  have h := r.space.valid.workspace r.ready.space
  exact h.usable _ _ (by decide) (by have := h.space; omega)

structure Frame (l : Layout) (k : Stack) (s t : Arm64.Memory) : Prop where
  writes : ∀ q : Address, (∀ d ≤ k.depth, ¬(stackRegion k.child d).Contains q) →
    ¬k.returnSlot.Contains q → ¬(domain l).Contains q → t.cells q = s.cells q

theorem Frame.outside (h : Frame l k s t) (fits : k.fits) (q : Address)
    (free : ¬k.full.Contains q) (miss : ¬(domain l).Contains q) : t.cells q = s.cells q :=
  h.writes q (fun _ small bad => free (Stack.child_in fits small q bad))
    (fun bad => free (Stack.link_in fits q bad)) miss

theorem Frame.localFrame (h : Frame l k s t) (r : Room l v k) : Unchanged s t k.localFrame := by
  intro q hit
  exact h.writes q (fun _ small z => Stack.child_local r.space.room small q ⟨z,hit⟩)
    (fun z => Stack.link_local r.space.room q ⟨z,hit⟩)
    (fun z => r.space.scratch q ⟨Stack.local_in r.space.room q hit,(usable r).inside q z⟩)

theorem Frame.column (h : Frame l k s t) (r : Room l v k) (i : Nat) (lt : i < 10) :
    Unchanged s t (Columns.area l v i) := by
  have w := r.space.valid.workspace r.ready.space
  have sep : (domain l).Disjoint (Columns.area l v i) := by
    apply w.separate (a := 0) (al := 262144)
    all_goals
      have := w.space
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
        simp only [Columns.offset,Columns.bytes]
        omega
      | _+10 => omega
  intro q hit
  exact h.outside r.space.room q
    (fun z => r.space.scratch q ⟨z,(Columns.usable r.space.valid r.ready i (by omega)).inside q hit⟩)
    (fun z => sep q ⟨z,hit⟩)

theorem Frame.point (h : Frame l k s t) (r : Room l v k) (b : Linear) :
    Unchanged s t (Linear.output b l v) := by
  have w := r.space.valid.workspace r.ready.space
  have sep : (domain l).Disjoint (Linear.output b l v) := by
    apply w.separate (a := 0) (al := 262144)
    all_goals have := w.space; cases b <;> simp [Linear.result] <;> omega
  intro q hit
  exact h.outside r.space.room q
    (fun z => r.space.scratch q ⟨z,(Linear.output_info b r).inside q hit⟩)
    (fun z => sep q ⟨z,hit⟩)

#print axioms usable
#print axioms Frame.outside
#print axioms Frame.localFrame
#print axioms Frame.column
#print axioms Frame.point
end Crypto.Kzg.VerifyCellKzgProofBatch.Shifts
