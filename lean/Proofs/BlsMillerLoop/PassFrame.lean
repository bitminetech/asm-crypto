import Proofs.BlsMillerLoop.SeedAccess

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsMillerLoop

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion_valid)

/-- The counter lives in a register on ARM and RISC-V. The native x86
    frame starts with a single mutable word below the six saved registers. -/
def Stack.counterArea (k : Stack) : Region := ⟨k.body,k.link⟩

structure PassFrame (b : Buffers) (k : Stack) (m n : Arm64.Memory) : Prop where
  fixed : Preserves b k m n
  saved : ∀ p, k.localFrame.Contains p → ¬k.counterArea.Contains p → n.cells p = m.cells p

def CounterWrite (k : Stack) (m n : Arm64.Memory) :=
  ∀ p, ¬k.counterArea.Contains p → n.cells p = m.cells p

variable {b : Buffers} {k : Stack} {m n t : Arm64.Memory} {r : Region}

theorem Stack.local_valid (fits : k.fits) : k.localFrame.Valid := by
  apply stackRegion_valid
  unfold Stack.fits Stack.size at fits
  omega

theorem Stack.counter_in (fits : k.fits) (own : k.link ≤ k.own) : Within k.counterArea k.full := by
  intro p hit
  apply Stack.local_in fits
  change k.body.toNat ≤ p.toNat ∧ p.toNat < k.body.toNat + k.own
  change k.body.toNat ≤ p.toNat ∧ p.toNat < k.body.toNat + k.link at hit
  omega

theorem Stack.counter_valid (fits : k.fits) (own : k.link ≤ k.own) : k.counterArea.Valid := by
  have h := Stack.local_valid fits
  change k.body.toNat + k.own ≤ 2^64 at h
  change k.body.toNat + k.link ≤ 2^64
  omega

theorem Impact.passFrame (h : Impact b k m n) : PassFrame b k m n :=
  ⟨h.outside,fun p hit _ => h.saved p hit⟩

theorem PassFrame.trans (h : PassFrame b k m n) (g : PassFrame b k n t) : PassFrame b k m t :=
  ⟨h.fixed.trans g.fixed,fun p hit away => (g.saved p hit away).trans (h.saved p hit away)⟩

theorem CounterWrite.passFrame (h : CounterWrite k m n) (b : Buffers)
    (fits : k.fits) (own : k.link ≤ k.own) : PassFrame b k m n :=
  ⟨fun p away => h p (fun hit => away (.inr (.inr (.inl (Stack.counter_in fits own p hit))))),
    fun p _ => h p⟩

theorem CounterWrite.keep (h : CounterWrite k m n) (fits : k.fits) (own : k.link ≤ k.own)
    (apart : k.full.Disjoint r) : Unchanged m n r :=
  fun p hit => h p (fun slot => apart p ⟨Stack.counter_in fits own p slot,hit⟩)

theorem CounterWrite.seed {xs : List Pair} {i : Nat} (h : CounterWrite k m n)
    (fits : k.fits) (own : k.link ≤ k.own) (frame : Frame b k.full)
    (state : Seeded b xs m i) : Seeded b xs n i :=
  state.keep frame.buffers (h.keep fits own frame.entries)

theorem CounterWrite.holds {v : State} (h : CounterWrite k m n)
    (fits : k.fits) (own : k.link ≤ k.own) (frame : Frame b k.full)
    (state : Holds b m v) : Holds b n v :=
  state.keep frame.buffers (h.keep fits own frame.entries) (h.keep fits own frame.output)

#print axioms Stack.local_valid
#print axioms Stack.counter_in
#print axioms Stack.counter_valid
#print axioms Impact.passFrame
#print axioms PassFrame.trans
#print axioms CounterWrite.passFrame
#print axioms CounterWrite.keep
#print axioms CounterWrite.seed
#print axioms CounterWrite.holds

end Crypto.BlsMillerLoop
