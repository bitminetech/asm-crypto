import Proofs.KzgVerifyBlobKzgProofBatch.CallerChildren

set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.Caller
open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Within Unchanged)
open Crypto.HMACSHA256 (stackRegion regionSlice)

variable {l : Layout} {v : Input} {k : Stack} {m t n : Arm64.Memory}
  {r : Region} {depth : Nat}

/-- Callees may use the child stack, the call slot and the scratch body.
    The caller's local frame, including its return PC, must survive. -/
structure Effect (l : Layout) (v : Input) (k : Stack) (m n : Arm64.Memory) : Prop where
  header : Unchanged m n l.header
  frame : ∀ q, ¬(l.scratch v).Contains q → ¬k.returnSlot.Contains q →
    ¬(stackRegion k.child k.depth).Contains q → n.cells q = m.cells q

theorem Effect.refl (l : Layout) (v : Input) (k : Stack) (m : Arm64.Memory) :
    Effect l v k m m := ⟨fun _ _ => rfl,fun _ _ _ _ => rfl⟩

theorem Effect.trans (a : Effect l v k m t) (b : Effect l v k t n) : Effect l v k m n :=
  ⟨a.header.trans b.header,fun q w x y => (b.frame q w x y).trans (a.frame q w x y)⟩

theorem Effect.keep (e : Effect l v k m n) (h : Space l v k)
    (scratch : (l.scratch v).Disjoint r) (stack : k.full.Disjoint r) : Unchanged m n r :=
  fun q hit => e.frame q (fun bad => scratch q ⟨bad,hit⟩)
    (fun bad => stack q ⟨Stack.link_in h.room q bad,hit⟩)
    (fun bad => stack q ⟨Stack.child_in h.room (Nat.le_refl _) q bad,hit⟩)

theorem Effect.inputs (e : Effect l v k m n) (h : Space l v k)
    (data : Contents l v m) : Contents l v n :=
  data.keep h.valid (fun i => e.keep h (fun q hit => h.valid.stable i q hit.symm) (h.inputs i))
    e.header

theorem Effect.rollback (e : Effect l v k m n) (h : Space l v k) : Unchanged m n l.out :=
  e.keep h h.valid.disjoint h.out

theorem Effect.locals (e : Effect l v k m n) (h : Space l v k) : Unchanged m n k.localFrame :=
  fun q hit => e.frame q (fun bad => h.scratch q ⟨Stack.local_in h.room q hit,bad⟩)
    (fun bad => Stack.link_local h.room q ⟨bad,hit⟩)
    (fun bad => Stack.child_local h.room (Nat.le_refl _) q ⟨bad,hit⟩)

theorem Space.effect (h : Space l v k) (fits : depth ≤ k.depth)
    (inside : Within r (l.scratch v)) (head : l.header.Disjoint r)
    (writes : ∀ q, ¬(stackRegion k.child depth).Contains q → ¬k.returnSlot.Contains q →
      ¬r.Contains q → n.cells q = m.cells q) : Effect l v k m n := by
  refine ⟨?_,?_⟩
  · intro q hit
    have hdr := h.valid.header_in q hit
    exact writes q (fun bad => h.scratchChild fits q ⟨bad,hdr⟩)
      (fun bad => h.linkScratch q ⟨bad,hdr⟩) (fun bad => head q ⟨hit,bad⟩)
  · intro q work link stack
    have sub : Within (stackRegion k.child depth) (stackRegion k.child k.depth) := by
      let child : Stack := ⟨k.child,depth,0,k.depth-depth⟩
      have size : child.size = k.depth := by
        change depth + 0 + (k.depth-depth) = k.depth
        omega
      have fit : child.fits := by rw [Stack.fits,size]; exact Stack.available h.room
      have eq : child.full = stackRegion k.child k.depth := by rw [Stack.full,size]
      rw [← eq]
      exact Stack.local_in fit
    exact writes q (mt (sub q) stack) link (mt (inside q) work)

theorem Space.slot (h : Space l v k) {off len : Nat} (fits : depth ≤ k.depth)
    (area : BatchImages.Workspace.Usable (l.scratch v) off len)
    (writes : ∀ q, ¬(stackRegion k.child depth).Contains q → ¬k.returnSlot.Contains q →
      ¬(BatchImages.Workspace.slot (l.scratch v) off len).Contains q → n.cells q = m.cells q) :
    Effect l v k m n := by
  have eq : regionSlice (l.scratch v) 0 8 = l.header := by
    simp [regionSlice,Layout.scratch,Layout.header]
  exact h.effect fits area.inside (eq ▸ area.header) writes

#print axioms Effect.refl
#print axioms Effect.trans
#print axioms Effect.keep
#print axioms Effect.inputs
#print axioms Effect.rollback
#print axioms Effect.locals
#print axioms Space.effect
#print axioms Space.slot
end Crypto.Kzg.VerifyBlobKzgProofBatch.Caller
