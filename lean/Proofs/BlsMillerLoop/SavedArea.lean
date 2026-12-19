import Proofs.BlsMillerLoop.PassFrame

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsMillerLoop

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion_slice)

def Stack.savedArea (k : Stack) := stackRegion k.sp (k.own-k.link)

def LocalWrite (k : Stack) (m n : Arm64.Memory) :=
  ∀ p, ¬k.localFrame.Contains p → n.cells p = m.cells p

variable {b : Buffers} {k : Stack} {m n t : Arm64.Memory} {r : Region} {xs : List Pair}

theorem Stack.save_slice (k : Stack) (own : k.link ≤ k.own) :
    regionSlice k.localFrame k.link (k.own-k.link) = k.savedArea := by
  rw [localFrame,stackRegion_slice _ _ _ _ own]
  rfl

theorem Stack.save_valid (fit : k.fits) (own : k.link ≤ k.own) : k.savedArea.Valid := by
  rw [← k.save_slice own]
  exact regionSlice_valid _ _ _ (Stack.local_valid fit) (by change _ ≤ k.own;omega)

theorem Stack.save_in (fit : k.fits) (own : k.link ≤ k.own) : Within k.savedArea k.localFrame := by
  rw [← k.save_slice own]
  exact regionSlice_inside _ _ _ (Stack.local_valid fit) (by change _ ≤ k.own;omega)

theorem Stack.save_apart (fit : k.fits) (own : k.link ≤ k.own) :
    k.counterArea.Disjoint k.savedArea := by
  have first : regionSlice k.localFrame 0 k.link = k.counterArea := by
    rw [localFrame,stackRegion_slice _ _ _ _ (Nat.zero_le _),Nat.sub_zero];rfl
  rw [← first,← k.save_slice own]
  exact regionSlices_disjoint _ _ _ _ _ (Stack.local_valid fit) (by omega) (by change _ ≤ k.own;omega)

theorem PassFrame.preservesSaved (h : PassFrame b k m n) (fit : k.fits) (own : k.link ≤ k.own) :
    Unchanged m n k.savedArea :=
  fun p hit => h.saved p (Stack.save_in fit own p hit) (fun c => Stack.save_apart fit own p ⟨c,hit⟩)

theorem LocalWrite.fixed (h : LocalWrite k m n) (b : Buffers) (fit : k.fits) : Preserves b k m n :=
  fun p away => h p (fun hit => away (.inr (.inr (.inl (Stack.local_in fit p hit)))))

theorem LocalWrite.seed (h : LocalWrite k m n) (fit : k.fits) (frame : Frame b k.full)
    (input : AtEntry b m xs) : Seeded b xs n 0 := by
  have initial : Seeded b xs m 0 := ⟨input,Nat.zero_le _,fun _ _ lt => False.elim (Nat.not_lt_zero _ lt)⟩
  exact initial.keep frame.buffers fun p hit =>
    h p (fun localHit => frame.entries p ⟨Stack.local_in fit p localHit,hit⟩)

#print axioms Stack.save_slice
#print axioms Stack.save_valid
#print axioms Stack.save_in
#print axioms Stack.save_apart
#print axioms PassFrame.preservesSaved
#print axioms LocalWrite.fixed
#print axioms LocalWrite.seed

end Crypto.BlsMillerLoop
