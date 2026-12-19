import Proofs.BlsPairingCheck.Records
import Proofs.BlsPairingCheck.Access

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsPairingCheck

open Crypto.Poly1305 (Word)
open Crypto.Baseline (BorrowScope)
open Crypto.BlsMillerLoop (Stack Unchanged)

structure Protection (l : Layout) (k : Stack) (sc : BorrowScope) : Prop where
  records : ∀ p, l.input.Contains p → sc.shared p
  writes : ∀ p, sc.exclusive p ↔ written l k.full p
  distinct : ∀ p, sc.shared p → ¬sc.exclusive p

structure Published (l : Layout) (k : Stack) (sc : BorrowScope)
    (initial final : Arm64.Memory) (xs : List Pair) : Prop where
  value : final.read64 l.valid = if reference xs then 1 else 0
  inputs : Input l final xs
  preserved : Unchanged initial final l.input
  frame : ∀ p, sc.protected p → ¬written l k.full p → final.cells p = initial.cells p

variable {l : Layout} {k : Stack} {sc : BorrowScope} {m n o : Arm64.Memory} {xs : List Pair}

theorem Protection.publish (h : Protection l k sc) (v : Frame l k.full)
    (input : Input l m xs) (value : n.read64 l.valid = if reference xs then 1 else 0)
    (frame : Preserves l k.full m n)
    (same : ∀ p, sc.protected p → n.cells p = o.cells p) : Published l k sc m o xs := by
  have safe : ∀ p, sc.protected p → ¬written l k.full p → o.cells p = m.cells p :=
    fun p held no => (same p held).symm.trans (frame p no)
  have preserved : Unchanged m o l.input := fun p hit =>
    (same p (.inl (h.records p hit))).symm.trans (frame.input v p hit)
  have output : Unchanged n o l.output :=
    fun p hit => (same p (.inr ((h.writes p).mpr (.inl hit)))).symm
  exact ⟨(keep_word output v.output).trans value,input.keep v preserved,preserved,safe⟩

theorem Published.shared (r : Published l k sc m o xs) (h : Protection l k sc)
    (p : Word) (held : sc.shared p) : o.cells p = m.cells p :=
  r.frame p (.inl held) (mt (h.writes p).mpr (h.distinct p held))

#print axioms Protection.publish
#print axioms Published.shared

end Crypto.BlsPairingCheck
