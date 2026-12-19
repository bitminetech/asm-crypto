import Proofs.BlsMillerLoop.Impact

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsMillerLoop

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.BlsMiller (Layout Fixed)
open Crypto.HMACSHA256 (stackRegion)

structure Aligned (b : Buffers) : Prop where
  acc : b.f.toNat % 8 = 0
  pairs : b.pairs.toNat % 8 = 0
  work : b.work.toNat % 8 = 0

/-- Code and constants are valid and outside every possible write by the loop. -/
structure Protected (b : Buffers) (k : Stack) (r : Region) : Prop where
  valid : r.Valid
  outside : ∀ p, written b k.full p → ¬r.Contains p

variable {b : Buffers} {k : Stack} {r : Region} {l : Layout} {own i len : Nat}

theorem aligned_plus {a : Word} (aligned : a.toNat % 8 = 0) {n : Nat} (hn : n % 8 = 0) :
    (a + BitVec.ofNat 64 n).toNat % 8 = 0 := by
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),
    Nat.add_mod,aligned,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),hn]

theorem Aligned.row (a : Aligned b) (i : Nat) : (b.row i).toNat % 8 = 0 :=
  aligned_plus a.pairs (show (576 * i) % 8 = 0 by omega)

theorem Aligned.state (a : Aligned b) (i : Nat) : (b.row i + 288#64).toNat % 8 = 0 :=
  aligned_plus (a.row i) (by decide : 288 % 8 = 0)

theorem Aligned.scalar (a : Aligned b) (i : Nat) : (b.row i + 192#64).toNat % 8 = 0 :=
  aligned_plus (a.row i) (by decide : 192 % 8 = 0)

theorem Aligned.temp (a : Aligned b) : b.temp.toNat % 8 = 0 :=
  aligned_plus a.work (by decide : 288 % 8 = 0)

theorem Aligned.mulIn (a : Aligned b) (j : Fin 3) : (b.mulIn j).base.toNat % 8 = 0 := by
  fin_cases j
  · exact a.acc
  · exact aligned_plus a.acc (by decide : 288 % 8 = 0)
  · exact a.work

theorem Protected.fixed (p : Protected b k r) (a : AtRow b i l)
    (included : Within (l.stack own) k.full) : Fixed l own r :=
  fun x h => p.outside x (a.owned included h)

theorem Protected.stable (p : Protected b k r) {m n : Arm64.Memory}
    (frame : ∀ x, ¬written b k.full x → n.cells x = m.cells x) : Unchanged m n r :=
  fun x hit => frame x (fun h => p.outside x h hit)

theorem Stack.link_valid (fits : k.fits) : k.returnSlot.Valid := by
  rw [← k.slice_link]
  apply HMACSHA256.regionSlice_valid _ _ _ (Stack.valid fits)
  change _ ≤ k.size
  unfold Stack.size
  omega

theorem AtRow.link_fixed (a : AtRow b i l) (frame : Frame b k.full) (fits : k.fits)
    (loc : l.stack own = stackRegion k.child len) (room : len ≤ k.depth) :
    Fixed l own k.returnSlot := by
  intro p hit link
  rcases hit with point|line|stack
  · exact frame.entries p ⟨Stack.link_in fits p link,a.state_in frame.buffers p point⟩
  · exact frame.scratch p ⟨Stack.link_in fits p link,a.line_in p line⟩
  · rw [loc] at stack
    exact Stack.child_link fits room p ⟨stack,link⟩

#print axioms aligned_plus
#print axioms Aligned.row
#print axioms Aligned.state
#print axioms Aligned.scalar
#print axioms Aligned.temp
#print axioms Aligned.mulIn
#print axioms Protected.fixed
#print axioms Protected.stable
#print axioms Stack.link_valid
#print axioms AtRow.link_fixed

end Crypto.BlsMillerLoop
