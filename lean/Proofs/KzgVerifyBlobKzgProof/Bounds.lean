import Proofs.KzgVerifyBlobKzgProof.Workspace
import Proofs.KzgVerifyBlobKzgProof.Ready

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.VerifyBlobKzgProof

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Within Unchanged)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.Kzg.VerifyImpl (Slot)

variable {l : Layout} {v : Input} {k : Stack} {m n : Arm64.Memory} {d : Nat} {a b : Slot}

/-- Only the called function's stack, temporary storage, and destination can change. -/
structure Nested (l : Layout) (k : Stack) (d : Nat) (dest : Region) (m n : Arm64.Memory) : Prop where
  fits : d ≤ k.depth
  access : Retained m n
  frame : ∀ p, ¬(stackRegion k.child d).Contains p → ¬l.temp.Contains p → ¬dest.Contains p →
    n.cells p = m.cells p

variable {r : Region}

theorem Nested.trail (h : Nested l k d r m n) (s : Space l v k) (w : Workspace l v)
    (into : Within r (l.scratch v)) (clear : l.header.Disjoint r) :
    Trail l v k m n ∧ Unchanged m n k.localFrame := by
  have inside := Stack.child_in s.room h.fits
  have scratch (p : Address) (x : (l.scratch v).Contains p) :
      ¬(stackRegion k.child d).Contains p := fun y => s.scratch p ⟨inside p y,x⟩
  refine ⟨⟨⟨h.access,?_,?_,fun bad => (Nat.not_lt.mpr w.room bad).elim⟩,?_⟩,?_⟩
  · intro p st work _
    exact h.frame p (fun x => st (inside p x)) (fun x => work (w.temp_in p x))
      (fun x => work (into p x))
  · intro p head
    exact h.frame p (scratch p (s.valid.header_in p head)) (fun x => w.header_temp p ⟨head,x⟩)
      (fun x => clear p ⟨head,x⟩)
  · intro p out
    exact h.frame p (fun x => s.out p ⟨inside p x,out⟩)
      (fun x => s.valid.disjoint p ⟨w.temp_in p x,out⟩)
      (fun x => s.valid.disjoint p ⟨into p x,out⟩)
  · intro p saved
    have st := Stack.local_in s.room p saved
    exact h.frame p (fun x => Stack.child_local s.room h.fits p ⟨x,saved⟩)
      (fun x => s.scratch p ⟨st,w.temp_in p x⟩) (fun x => s.scratch p ⟨st,into p x⟩)

theorem Nested.output (h : Nested l k d (l.worker.slot a) m n)
    (s : Space l v k) (w : Workspace l v) :
    Trail l v k m n ∧ Unchanged m n k.localFrame :=
  h.trail s w (fun p x => w.valid.area_in w.room p (w.worker.inside a p x))
    (fun p x => w.valid.header_area w.room p ⟨x.1,w.worker.inside a p x.2⟩)

theorem Nested.poly (h : Nested l k d (l.worker.slot a) m n)
    (s : Space l v k) (w : Workspace l v) : Unchanged m n l.poly := by
  intro p hit
  exact h.frame p (fun x => s.scratch p ⟨Stack.child_in s.room h.fits p x,w.poly_in p hit⟩)
    (fun x => w.poly_temp p ⟨hit,x⟩) (fun x => w.poly_worker p ⟨hit,w.worker.inside a p x⟩)

theorem Nested.slot (h : Nested l k d r m n)
    (s : Space l v k) (w : Workspace l v) (a : Slot) (clear : r.Disjoint (l.worker.slot a)) :
    Unchanged m n (l.worker.slot a) := by
  intro p hit
  have inWorker := w.worker.inside a p hit
  exact h.frame p (fun x => s.scratch p ⟨Stack.child_in s.room h.fits p x,w.valid.area_in w.room p inWorker⟩)
    (fun x => w.worker_temp p ⟨inWorker,x⟩) (fun x => clear p ⟨x,hit⟩)

theorem Commitment.same (h : Commitment l v m) (w : Workspace l v)
    (eq : Unchanged m n (l.worker.slot .commitment)) : Commitment l v n := by
  obtain ⟨c,hc,cm⟩ := h
  rw [VerifyImpl.Layout.at_slot] at eq
  exact ⟨c,hc,cm.preserve (w.worker.extent .commitment) eq⟩

theorem Z.same (h : Z l v m) (w : Workspace l v)
    (eq : Unchanged m n (l.worker.slot .z)) : Z l v n := by
  obtain ⟨z,hz,zm⟩ := h
  rw [VerifyImpl.Layout.at_slot] at eq
  exact ⟨z,hz,zm.keep (w.worker.extent .z) eq⟩

#print axioms Nested.trail
#print axioms Nested.output
#print axioms Nested.poly
#print axioms Nested.slot
#print axioms Commitment.same
#print axioms Z.same

end Crypto.Kzg.VerifyBlobKzgProof
