import Proofs.KzgVerifyBlobKzgProofBatch.CallerProgress
import Proofs.KzgVerifyBlobKzgProofBatch.PacketAccess

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.Caller
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.BlsMillerLoop (Stack Within Unchanged)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Kzg.BatchImages.Workspace (Ready slot)

variable {p : BorrowScope} {l : Layout} {v : Input} {k : Stack} {d len save : Nat}
  {m n t : Arm64.Memory} {r : Region}

/-- Only the pairing call publishes the answer. Its private stack can include
    released loop locals, while the caller's saved words remain protected. -/
structure Published (p : BorrowScope) (l : Layout) (v : Input) (k : Stack) (save : Nat)
    (m n : Arm64.Memory) : Prop where
  header : Unchanged m n l.header
  saved : Unchanged m n (stackRegion k.sp save)
  frame : ∀ q, p.protected q → ¬(l.scratch v).Contains q → ¬k.full.Contains q →
    ¬l.out.Contains q → n.cells q = m.cells q

theorem Published.inputs (e : Published p l v k save m n) (h : Space l v k)
    (held : Borrow p l v k) (data : Contents l v m) : Contents l v n :=
  data.keep h.valid (fun i q hit => e.frame q (held.inputs i q hit)
    (fun bad => h.valid.stable i q ⟨hit,bad⟩) (fun bad => h.inputs i q ⟨bad,hit⟩)
    (fun bad => h.valid.output i q ⟨hit,bad⟩)) e.header

theorem Published.returnWord (e : Published p l v k save m n)
    (fit : k.fits) (held : Borrow p l v k) (link : k.link = 8) (a : ReturnSlot l v k) :
    n.read64 k.sp = m.read64 k.sp :=
  BlsPairingCheck.keep_word (fun q hit => e.frame q (held.link link q hit)
    (fun bad => a.scratch q ⟨bad,hit⟩) (fun bad => above fit q ⟨bad,hit⟩)
    (fun bad => a.output q ⟨bad,hit⟩)) a.valid

theorem Unpublished.publish (e : Unpublished l v k save m n)
    (h : Published p l v k save n t) : Published p l v k save m t :=
  ⟨e.header.trans h.header,e.saved.trans h.saved,
    fun q g w x y => (h.frame q g w x y).trans (e.frame q w x)⟩

theorem Progress.publish (e : Progress p l v k len save m n)
    (h : Published p l v k save n t) : Published p l v k save m t :=
  ⟨e.header.trans h.header,e.saved.trans h.saved,
    fun q g w x y => (h.frame q g w x y).trans (e.frame q g w x)⟩

theorem Space.publish (h : Space l v k) (split : Split k d save)
    (ready : Ready (l.scratch v) v.capacity v.blobs.size)
    (inside : Within r k.full) (away : r.Disjoint (stackRegion k.sp save))
    (writes : BlsPairingCheck.Preserves (layout (l.scratch v) l.valid) r m n) :
    Published p l v k save m n := by
  have work := ready.usable 525800 4608 (by decide) (by have := ready.space;omega)
  have eq : regionSlice (l.scratch v) 0 8 = l.header := by
    simp [regionSlice,Layout.scratch,Layout.header]
  have disj := work.header
  rw [eq] at disj
  constructor
  · intro q hit
    have hdr := h.valid.header_in q hit
    apply writes q
    rintro (bad | bad | bad)
    · exact h.valid.disjoint q ⟨hdr,bad⟩
    · exact disj q ⟨hit,bad⟩
    · exact h.scratch q ⟨inside q bad,hdr⟩
  · intro q hit
    have saved := split.savedIn q hit
    apply writes q
    rintro (bad | bad | bad)
    · exact h.out q ⟨saved,bad⟩
    · exact h.scratch q ⟨saved,work.inside q bad⟩
    · exact away q ⟨bad,hit⟩
  · intro q _ scratch stack out
    apply writes q
    rintro (bad | bad | bad)
    · exact out bad
    · exact scratch (work.inside q bad)
    · exact stack (inside q bad)

#print axioms Published.inputs
#print axioms Published.returnWord
#print axioms Unpublished.publish
#print axioms Progress.publish
#print axioms Space.publish
end Crypto.Kzg.VerifyBlobKzgProofBatch.Caller
