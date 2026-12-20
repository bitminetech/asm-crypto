import Proofs.KzgVerifyBlobKzgProofBatch.CallerEffect

set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.Caller
open Crypto.Baseline (Region)
open Crypto.BlsMillerLoop (Unchanged Within Stack)
open Crypto.HMACSHA256 (stackRegion)

variable {k : Stack} {l : Layout} {v : Input} {m n t : Arm64.Memory}
  {r : Region} {d size : Nat}

/-- Until publication the stack and scratch body are private to the call.
    This also records the original saved words needed at return. -/
structure Unpublished (l : Layout) (v : Input) (k : Stack) (size : Nat)
    (m n : Arm64.Memory) : Prop where
  header : Unchanged m n l.header
  saved : Unchanged m n (stackRegion k.sp size)
  frame : ∀ q, ¬(l.scratch v).Contains q → ¬k.full.Contains q → n.cells q = m.cells q

theorem Unpublished.refl (l : Layout) (v : Input) (k : Stack) (size : Nat) (m : Arm64.Memory) :
    Unpublished l v k size m m := ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ => rfl⟩

theorem Unpublished.trans (a : Unpublished l v k size m t) (b : Unpublished l v k size t n) :
    Unpublished l v k size m n :=
  ⟨a.header.trans b.header,a.saved.trans b.saved,fun q w x => (b.frame q w x).trans (a.frame q w x)⟩

theorem Unpublished.inputs (a : Unpublished l v k size m n) (h : Space l v k)
    (data : Contents l v m) : Contents l v n :=
  data.keep h.valid (fun i q hit => a.frame q (fun bad => h.valid.stable i q ⟨hit,bad⟩)
    (fun bad => h.inputs i q ⟨bad,hit⟩)) a.header

theorem Unpublished.rollback (a : Unpublished l v k size m n) (h : Space l v k) :
    Unchanged m n l.out :=
  fun q hit => a.frame q (fun bad => h.valid.disjoint q ⟨bad,hit⟩) (fun bad => h.out q ⟨bad,hit⟩)

theorem Effect.unpublished (e : Effect l v k m n) (h : Space l v k) (split : Split k d size) :
    Unpublished l v k size m n :=
  ⟨e.header,(e.locals h).sub split.savedLocal,fun q work stack =>
    e.frame q work (mt (Stack.link_in h.room q) stack)
      (mt (Stack.child_in h.room (Nat.le_refl _) q) stack)⟩

theorem Space.localWrite (h : Space l v k) (split : Split k d size)
    (loc : Within r (locals k d)) (outside : ∀ q, ¬r.Contains q → n.cells q = m.cells q) :
    Unpublished l v k size m n := by
  have inside := loc.trans split.localIn
  exact ⟨fun q hit => outside q (fun bad => h.scratch q ⟨inside q bad,h.valid.header_in q hit⟩),
    fun q hit => outside q (fun bad => split.disjoint q ⟨loc q bad,hit⟩),
    fun q _ away => outside q (mt (inside q) away)⟩

#print axioms Unpublished.refl
#print axioms Unpublished.trans
#print axioms Unpublished.inputs
#print axioms Unpublished.rollback
#print axioms Effect.unpublished
#print axioms Space.localWrite
end Crypto.Kzg.VerifyBlobKzgProofBatch.Caller
