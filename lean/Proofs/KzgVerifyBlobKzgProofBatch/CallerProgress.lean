import Proofs.KzgVerifyBlobKzgProofBatch.CallerBorrow

set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.Caller
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.BlsMillerLoop (Stack Within Unchanged)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)

variable {k : Stack} {l : Layout} {v : Input} {m n t : Arm64.Memory}
  {p : BorrowScope} {d save off len : Nat}

/-- During the loops the caller may update counters above the table of pointers.
    The saved registers and the table must survive every iteration. -/
structure Progress (p : BorrowScope) (l : Layout) (v : Input) (k : Stack) (len save : Nat)
    (m n : Arm64.Memory) : Prop where
  header : Unchanged m n l.header
  table : Unchanged m n (Caller.locals k len)
  saved : Unchanged m n (stackRegion k.sp save)
  frame : ∀ q, p.protected q → ¬(l.scratch v).Contains q → ¬k.full.Contains q →
    n.cells q = m.cells q

theorem Progress.refl (p l v k len save m) : Progress p l v k len save m m :=
  ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩

theorem Progress.trans (a : Progress p l v k len save m t) (b : Progress p l v k len save t n) :
    Progress p l v k len save m n :=
  ⟨a.header.trans b.header,a.table.trans b.table,a.saved.trans b.saved,
    fun q g w x => (b.frame q g w x).trans (a.frame q g w x)⟩

theorem Progress.inputs (e : Progress p l v k len save m n) (h : Space l v k)
    (held : Borrow p l v k) (data : Contents l v m) : Contents l v n :=
  data.keep h.valid (fun i q hit => e.frame q (held.inputs i q hit)
    (fun bad => h.valid.stable i q ⟨hit,bad⟩) (fun bad => h.inputs i q ⟨bad,hit⟩)) e.header

theorem Progress.word (e : Progress p l v k len save m n) (bounds : Split k d save)
    (size : len ≤ d) (fit : off + 8 ≤ len) :
    n.read64 (k.body + BitVec.ofNat 64 off) = m.read64 (k.body + BitVec.ofNat 64 off) := by
  have valid : (Caller.locals k len).Valid := by
    have sub := regionSlice_valid _ 0 len bounds.localValid (by change 0 + len ≤ d; omega)
    simpa [regionSlice,Caller.locals] using sub
  exact BlsPairingCheck.keep_word (e.table.sub (regionSlice_inside _ off 8 valid fit))
    (regionSlice_valid _ off 8 valid fit)

theorem Scheduled.progress (e : Scheduled p l v k m n) (h : Space l v k)
    (held : Borrow p l v k) (bounds : Split k d save) (size : len ≤ k.own) :
    Progress p l v k len save m n := by
  have valid := Crypto.HMACSHA256.stackRegion_valid k.sp k.own
    (by have := h.room; unfold Stack.fits Stack.size at this; omega)
  have sub : Within (Caller.locals k len) k.localFrame := by
    have eq : regionSlice k.localFrame 0 len = Caller.locals k len := by
      simp [regionSlice,Caller.locals,Stack.localFrame,stackRegion,Stack.body]
    rw [← eq]
    exact regionSlice_inside _ _ _ valid (by change 0 + len ≤ k.own; omega)
  have keep := e.locals h held
  exact ⟨e.header,keep.sub sub,keep.sub bounds.savedLocal,fun q g w x =>
    e.frame q g w (mt (Stack.link_in h.room q) x)
      (mt (Stack.child_in h.room (Nat.le_refl _) q) x)⟩

theorem Space.store (h : Space l v k) (bounds : Split k d save)
    (above : len ≤ off) (fit : off + 8 ≤ d) (x : Address) :
    Progress p l v k len save m (m.write64 (k.body + BitVec.ofNat 64 off) x) := by
  let r := regionSlice (Caller.locals k d) off 8
  have valid : r.Valid := regionSlice_valid _ off 8 bounds.localValid fit
  have sub : Within r (Caller.locals k d) := regionSlice_inside _ off 8 bounds.localValid fit
  have sep : (Caller.locals k len).Disjoint r := by
    have eq : regionSlice (Caller.locals k d) 0 len = Caller.locals k len := by simp [regionSlice,Caller.locals]
    rw [← eq]
    exact regionSlices_disjoint _ _ _ _ _ bounds.localValid (by omega) fit
  have outside : ∀ q, ¬r.Contains q →
      (m.write64 (k.body + BitVec.ofNat 64 off) x).cells q = m.cells q :=
    BlsPairingCheck.outside_store _ _ valid
  have keep := h.localWrite bounds sub outside
  exact ⟨keep.header,fun q hit => outside q (fun bad => sep q ⟨hit,bad⟩),keep.saved,
    fun q _ => keep.frame q⟩

#print axioms Progress.refl
#print axioms Progress.trans
#print axioms Progress.inputs
#print axioms Progress.word
#print axioms Scheduled.progress
#print axioms Space.store
end Crypto.Kzg.VerifyBlobKzgProofBatch.Caller
