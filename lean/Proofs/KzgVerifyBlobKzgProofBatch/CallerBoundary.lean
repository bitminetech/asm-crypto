import Proofs.KzgVerifyBlobKzgProofBatch.CallerPublished

set_option autoImplicit false
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.Caller
open Crypto.Baseline (BorrowScope)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchResult (required)

variable {p : BorrowScope} {l : Layout} {v : Input} {k : Stack} {m n t : Arm64.Memory}

/-- This frame is relative to the caller's original memory, before the first save. -/
structure Boundary (p : BorrowScope) (l : Layout) (v : Input) (k : Stack)
    (m n : Arm64.Memory) : Prop where
  header : Unchanged m n l.header
  short : v.capacity < required v.blobs.size → Unchanged m n (l.scratch v)
  frame : ∀ q, p.protected q → ¬(l.scratch v).Contains q → ¬k.full.Contains q →
    ¬l.out.Contains q → n.cells q = m.cells q

theorem Boundary.early (h : Valid l v) (scratch : Unchanged m n (l.scratch v))
    (outside : ∀ q, ¬k.full.Contains q → n.cells q = m.cells q) :
    Boundary p l v k m n :=
  ⟨scratch.sub h.header_in,fun _ => scratch,fun q _ _ away _ => outside q away⟩

theorem Boundary.finish (h : Space l v k) (enough : required v.blobs.size ≤ v.capacity)
    (header : Unchanged t n l.header)
    (frame : ∀ q, p.protected q → ¬(l.scratch v).Contains q → ¬k.full.Contains q →
      ¬l.out.Contains q → n.cells q = t.cells q)
    (save : ∀ q, ¬k.full.Contains q → t.cells q = m.cells q) :
    Boundary p l v k m n :=
  ⟨fun q hit => (header q hit).trans (save q (fun bad =>
      h.scratch q ⟨bad,h.valid.header_in q hit⟩)),
    fun small => absurd small (Nat.not_lt.mpr enough),
    fun q held w x y => (frame q held w x y).trans (save q x)⟩

theorem Boundary.transport (b : Boundary p l v k m n) (h : Valid l v)
    (held : Borrow p l v k) (cells : ∀ q, p.protected q → t.cells q = n.cells q) :
    Boundary p l v k m t :=
  ⟨b.header.trans (fun q hit => cells q (held.scratch q (h.header_in q hit))),
    fun small => (b.short small).trans (fun q hit => cells q (held.scratch q hit)),
    fun q guard w x y => (cells q guard).trans (b.frame q guard w x y)⟩

#print axioms Boundary.early
#print axioms Boundary.finish
#print axioms Boundary.transport
end Crypto.Kzg.VerifyBlobKzgProofBatch.Caller
