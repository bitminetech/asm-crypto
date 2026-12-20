import Proofs.KzgVerifyBlobKzgProofBatch.CallerRestore
import Proofs.KzgVerifyBlobKzgProofBatch.TranscriptScalar
import Proofs.KzgVerifyBlobKzgProofBatch.TranscriptDomain

set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.Caller
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.BlsMillerLoop (Stack Within Unchanged)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_inside regionSlice_valid)
open Crypto.Kzg.BatchImages.Workspace (slot blobData Usable Ready)

variable {k : Stack} {l : Layout} {v : Input} {m n t : Arm64.Memory}
  {parent : BorrowScope} {r : Region} {depth off len : Nat}

/-- Memory that must remain protected across scheduled calls to the serializers. -/
structure Borrow (parent : BorrowScope) (l : Layout) (v : Input) (k : Stack) : Prop where
  inputs : ∀ i q, (l.source i).Contains q → parent.protected q
  scratch : ∀ q, (l.scratch v).Contains q → parent.protected q
  frame : ∀ q, k.full.Contains q → parent.protected q
  output : ∀ q, l.out.Contains q → parent.protected q
  link : k.link = 8 → ∀ q, (⟨k.sp,8⟩ : Region).Contains q → parent.protected q

/-- A call may write its own stack and scratch body. Other protected bytes
    outside those regions remain unchanged, including the caller's locals. -/
structure Scheduled (parent : BorrowScope) (l : Layout) (v : Input) (k : Stack)
    (m n : Arm64.Memory) : Prop where
  header : Unchanged m n l.header
  frame : ∀ q, parent.protected q → ¬(l.scratch v).Contains q → ¬k.returnSlot.Contains q →
    ¬(stackRegion k.child k.depth).Contains q → n.cells q = m.cells q

theorem Effect.scheduled (e : Effect l v k m n) (parent : BorrowScope) :
    Scheduled parent l v k m n := ⟨e.header,fun q _ => e.frame q⟩

theorem Scheduled.trans (a : Scheduled parent l v k m t) (b : Scheduled parent l v k t n) :
    Scheduled parent l v k m n :=
  ⟨a.header.trans b.header,fun q p w x y => (b.frame q p w x y).trans (a.frame q p w x y)⟩

theorem Scheduled.keep (e : Scheduled parent l v k m n) (h : Space l v k)
    (guard : ∀ q, r.Contains q → parent.protected q)
    (scratch : (l.scratch v).Disjoint r) (stack : k.full.Disjoint r) : Unchanged m n r :=
  fun q hit => e.frame q (guard q hit) (fun bad => scratch q ⟨bad,hit⟩)
    (fun bad => stack q ⟨Stack.link_in h.room q bad,hit⟩)
    (fun bad => stack q ⟨Stack.child_in h.room (Nat.le_refl _) q bad,hit⟩)

theorem Scheduled.inputs (e : Scheduled parent l v k m n) (h : Space l v k)
    (held : Borrow parent l v k) (data : Contents l v m) : Contents l v n :=
  data.keep h.valid (fun i => e.keep h (held.inputs i)
    (fun q hit => h.valid.stable i q hit.symm) (h.inputs i)) e.header

theorem Scheduled.locals (e : Scheduled parent l v k m n) (h : Space l v k)
    (held : Borrow parent l v k) : Unchanged m n k.localFrame :=
  fun q hit => e.frame q (held.frame q (Stack.local_in h.room q hit))
    (fun bad => h.scratch q ⟨Stack.local_in h.room q hit,bad⟩)
    (fun bad => Stack.link_local h.room q ⟨bad,hit⟩)
    (fun bad => Stack.child_local h.room (Nat.le_refl _) q ⟨bad,hit⟩)

theorem Space.scheduled (h : Space l v k) (held : Borrow parent l v k)
    (fits : depth ≤ k.depth) (area : Usable (l.scratch v) off len)
    (writes : ∀ q, parent.protected q → ¬(stackRegion k.child depth).Contains q →
      ¬k.returnSlot.Contains q → ¬(Crypto.Kzg.BatchImages.Workspace.slot (l.scratch v) off len).Contains q →
      n.cells q = m.cells q) : Scheduled parent l v k m n := by
  have eq : regionSlice (l.scratch v) 0 8 = l.header := by
    simp [regionSlice,Layout.scratch,Layout.header]
  have head : l.header.Disjoint (Crypto.Kzg.BatchImages.Workspace.slot (l.scratch v) off len) := eq ▸ area.header
  constructor
  · intro q hit
    have hdr := h.valid.header_in q hit
    exact writes q (held.scratch q hdr) (fun bad => h.scratchChild fits q ⟨bad,hdr⟩)
      (fun bad => h.linkScratch q ⟨bad,hdr⟩) (fun bad => head q ⟨hit,bad⟩)
  · intro q guard work link stack
    have sub : Within (stackRegion k.child depth) (stackRegion k.child k.depth) := by
      let child : Stack := ⟨k.child,depth,0,k.depth-depth⟩
      have size : child.size = k.depth := by
        change depth + 0 + (k.depth-depth) = k.depth
        omega
      have fit : child.fits := by rw [Stack.fits,size]; exact Stack.available h.room
      have eq : child.full = stackRegion k.child k.depth := by rw [Stack.full,size]
      rw [← eq]
      exact Stack.local_in fit
    exact writes q guard (mt (sub q) stack) link (mt (area.inside q) work)

theorem Space.initialize (h : Space l v k)
    (ready : Ready (l.scratch v) v.capacity v.blobs.size) (x : Address) :
    Effect l v k m (Transcript.init m (Transcript.work (l.scratch v) v.blobs.size).base x) := by
  have fit : 8 + blobData v.blobs.size + 56 ≤ (l.scratch v).bytes := by
    have := ready.space
    unfold blobData
    omega
  have area := ready.usable (blobData v.blobs.size) 56 (by unfold blobData; omega) fit
  apply h.slot (Nat.zero_le _) area
  intro q _ _ miss
  exact Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ 7 _
    (Crypto.ARM64.Imported.caller_outside_delta _ area.valid q miss)

#print axioms Effect.scheduled
#print axioms Scheduled.trans
#print axioms Scheduled.keep
#print axioms Scheduled.inputs
#print axioms Scheduled.locals
#print axioms Space.scheduled
#print axioms Space.initialize
end Crypto.Kzg.VerifyBlobKzgProofBatch.Caller
