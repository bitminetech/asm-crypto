import Proofs.BlsMillerLoop.Pool
import Proofs.BlsMillerLoop.Seeding

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsMillerLoop

open Crypto.Poly1305 (Word)
open Crypto.Baseline (BorrowScope)

structure Protection (b : Buffers) (k : Stack) (sc : BorrowScope) : Prop where
  records : ∀ p, b.entries.Contains p → sc.protected p
  writes : ∀ p, sc.exclusive p ↔ written b k.full p
  distinct : ∀ p, sc.shared p → ¬sc.exclusive p

structure Published (b : Buffers) (k : Stack) (sc : BorrowScope)
    (initial final : Arm64.Memory) (xs : List Pair) : Prop where
  holds : Holds b final (evaluate xs)
  acc : Acc final b.f (reference xs)
  inputs : Pairs final b.pairs xs
  sources : ∀ i, i < b.count → Unchanged initial final (source (b.row i))
  frame : ∀ p, sc.protected p → ¬written b k.full p → final.cells p = initial.cells p

variable {b : Buffers} {k : Stack} {sc : BorrowScope} {m n o : Arm64.Memory} {xs : List Pair}

theorem Protection.publish (h : Protection b k sc) (v : Frame b k.full)
    (value : Holds b n (evaluate xs)) (frame : Preserves b k m n)
    (same : ∀ p, sc.protected p → n.cells p = o.cells p) : Published b k sc m o xs := by
  have result := value.keep v.buffers (n := o)
    (fun p hit => (same p (h.records p hit)).symm)
    (fun p hit => (same p (.inr ((h.writes p).mpr (.inl hit)))).symm)
  obtain ⟨a,d⟩ := result.result
  have safe : ∀ p, sc.protected p → ¬written b k.full p → o.cells p = m.cells p :=
    fun p held no => (same p held).symm.trans (frame p no)
  refine ⟨result,a,d,?_,safe⟩
  intro i hi p hit
  exact safe p (h.records p (row_inside v.buffers.entries hi (source_inside hit)))
    (written.readonly v hi hit)

theorem Published.shared (r : Published b k sc m o xs) (h : Protection b k sc)
    (p : Word) (held : sc.shared p) : o.cells p = m.cells p :=
  r.frame p (.inl held) (mt (h.writes p).mpr (h.distinct p held))

#print axioms Protection.publish
#print axioms Published.shared

end Crypto.BlsMillerLoop
