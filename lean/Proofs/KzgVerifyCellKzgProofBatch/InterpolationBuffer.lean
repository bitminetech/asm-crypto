import Proofs.KzgVerifyCellKzgProofBatch.InterpolationStep

set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 3500000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Accumulator
open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside stackRegion)
open BatchImages.Workspace (slot Usable)
open Table (Room)
open CellRow (make)
open EthLib.Cryptography.Kzg (CosetEvals)

variable {l : Layout} {v : Input} {k : Stack} {m n t : Arm64.Memory} {i j : Nat}
  {y : Values} {es : Array CosetEvals}

def buffer (l : Layout) (v : Input) := slot (l.scratch v) 266336 2080
def roots (l : Layout) (v : Input) := regionSlice (buffer l v) 0 2048
def inverse (l : Layout) (v : Input) := regionSlice (buffer l v) 2048 32

theorem buffer_ok (r : Room l v k) : Usable (l.scratch v) 266336 2080 := by
  have w := r.space.valid.workspace r.ready.space
  exact w.usable _ _ (by decide) (by have := w.space; omega)

theorem subregions (r : Room l v k) :
    Within (roots l v) (buffer l v) ∧ Within (inverse l v) (buffer l v) :=
  ⟨regionSlice_inside _ _ _ (buffer_ok r).valid (by change 0 + 2048 ≤ 2080; decide),
    regionSlice_inside _ _ _ (buffer_ok r).valid (by change 2048 + 32 ≤ 2080; decide)⟩

structure Frame (l : Layout) (v : Input) (k : Stack) (i : Nat) (m t : Arm64.Memory) : Prop where
  lt : i < v.commitments.size
  writes : ∀ q : Address, (k.full.Contains q ∨ (l.scratch v).Contains q) →
    (∀ d ≤ k.depth, ¬(stackRegion k.child d).Contains q) →
    ¬(buffer l v).Contains q → ¬(make l v i).poly.Contains q → t.cells q = m.cells q

theorem Frame.outside (h : Frame l v k i m t) (r : Room l v k) (q : Address)
    (inside : (l.scratch v).Contains q) (miss : ¬(buffer l v).Contains q) (away : ¬(make l v i).poly.Contains q) :
    t.cells q = m.cells q :=
  h.writes q (.inr inside) (fun _ small bad => r.space.scratch q ⟨Stack.child_in r.space.room small q bad,inside⟩) miss away

theorem Frame.localFrame (h : Frame l v k i m t) (r : Room l v k) : Unchanged m t k.localFrame := by
  intro q hit
  have free := fun bad => r.space.scratch q ⟨Stack.local_in r.space.room q hit,bad⟩
  exact h.writes q (.inl (Stack.local_in r.space.room q hit)) (fun _ small bad => Stack.child_local r.space.room small q ⟨bad,hit⟩)
    (fun bad => free ((buffer_ok r).inside q bad))
    (fun bad => free ((Columns.usable r.space.valid r.ready 4 (by decide)).inside q (row_inside r h.lt q bad)))

theorem Frame.column (h : Frame l v k i m t) (r : Room l v k) (lt : j < 10) (q : Address)
    (hit : (Columns.area l v j).Contains q) (away : ¬(make l v i).poly.Contains q) :
    t.cells q = m.cells q := by
  have w := r.space.valid.workspace r.ready.space
  have sep (z : Nat) (low : z < 10) : (buffer l v).Disjoint (Columns.area l v z) := by
    apply w.separate (a := 266336) (al := 2080)
    all_goals
      have := w.space
      match z with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
        simp only [Columns.offset,Columns.bytes]
        omega
      | _+10 => omega
  exact h.outside r q ((Columns.usable r.space.valid r.ready j (by omega)).inside q hit) (fun bad => sep j lt q ⟨bad,hit⟩) away

theorem Frame.point (h : Frame l v k i m t) (r : Room l v k) (b : Linear) :
    Unchanged m t (Linear.output b l v) := by
  have w := r.space.valid.workspace r.ready.space
  have sep : (buffer l v).Disjoint (Linear.output b l v) := by
    apply w.separate
    all_goals have := w.space; cases b <;> simp [Linear.result] <;> omega
  intro q hit
  exact h.outside r q ((Linear.output_info b r).inside q hit)
    (fun bad => sep q ⟨bad,hit⟩)
    (fun bad => (b.prior r (i := 4) (by decide)).2 q ⟨row_inside r h.lt q bad,hit⟩)

theorem Frame.sum (h : Frame l v k i m t) (r : Room l v k) : Unchanged m t (area l v) := by
  have w := r.space.valid.workspace r.ready.space
  have sep : (area l v).Disjoint (buffer l v) :=
    w.separate (by decide) (by have := w.space; omega)
  intro q hit
  exact h.outside r q ((usable r).inside q hit)
    (fun bad => sep q ⟨hit,bad⟩)
    (fun bad => Accumulator.column r (i := 4) (by decide) q ⟨hit,row_inside r h.lt q bad⟩)

theorem Frame.next (h : Frame l v k i m t) (r : Room l v k) (a : Source l v y es i m) :
    Source l v y es (i+1) t := by
  have later (z : Nat) (lt : 4 < z) (hi : z < 10) : Unchanged m t (Columns.area l v z) :=
    fun q hit => h.column r hi q hit (fun bad =>
      Columns.separate r.space.valid r.ready lt (by omega) q ⟨row_inside r h.lt q bad,hit⟩)
  exact a.move r (Nat.le_succ _) (later 5 (by decide) (by decide)) (later 7 (by decide) (by decide))
    (fun _ ge lt q hit => h.column r (j := 4) (by decide) q (row_inside r lt q hit)
      (fun bad => rows_apart r ge lt q ⟨bad,hit⟩))

#print axioms buffer_ok
#print axioms subregions
#print axioms Frame.outside
#print axioms Frame.localFrame
#print axioms Frame.column
#print axioms Frame.point
#print axioms Frame.sum
#print axioms Frame.next
end Crypto.Kzg.VerifyCellKzgProofBatch.Accumulator
