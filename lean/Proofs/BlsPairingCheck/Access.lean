import Proofs.BlsPairingCheck.Records
import Proofs.BlsMillerLoop.Pool

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsPairingCheck

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.BlsMillerLoop (Within Unchanged Pairs Acc Stack aligned_plus)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

open Crypto.BlsMillerLoop (record table)
open Crypto.HMACSHA256 (stackRegion)

def internal (l : Layout) (stack : Region) (p : Word) :=
  l.scratch.Contains p ∨ stack.Contains p

def written (l : Layout) (stack : Region) (p : Word) :=
  l.output.Contains p ∨ internal l stack p

def borrowed (l : Layout) (stack : Region) (p : Word) :=
  l.input.Contains p ∨ written l stack p

structure Access (l : Layout) (stack : Region) (read write : Word → Prop) : Prop where
  frame : Frame l stack
  reads : ∀ p, borrowed l stack p → read p
  writes : ∀ p, written l stack p → write p

def Keeps (l : Layout) (s : Region) (m n : Arm64.Memory) :=
  ∀ p, ¬internal l s p → n.cells p = m.cells p

def Preserves (l : Layout) (s : Region) (m n : Arm64.Memory) :=
  ∀ p, ¬written l s p → n.cells p = m.cells p

variable {l : Layout} {s : Region} {m n : Arm64.Memory} {i j k : Nat} {a : Word}

variable {t : Arm64.Memory} {child : Region} {read write : Word → Prop} {xs : List Pair}

theorem Keeps.refl (l : Layout) (s : Region) (m : Arm64.Memory) : Keeps l s m m :=
  fun _ _ => rfl

theorem Keeps.trans (h : Keeps l s m n) (g : Keeps l s n t) : Keeps l s m t :=
  fun p no => (g p no).trans (h p no)

theorem Keeps.input (h : Keeps l s m n) (v : Frame l s) : Unchanged m n l.input := by
  intro p hit
  apply h p
  rintro (w|a)
  · exact v.inputWork p ⟨hit,w⟩
  · exact v.inputStack p ⟨a,hit⟩

theorem Keeps.output (h : Keeps l s m n) (v : Frame l s) : Unchanged m n l.output := by
  intro p hit
  apply h p
  rintro (w|a)
  · exact v.outputWork p ⟨hit,w⟩
  · exact v.outputStack p ⟨a,hit⟩

theorem Keeps.publish (h : Keeps l s m n)
    (store : ∀ p, ¬l.output.Contains p → t.cells p = n.cells p) : Preserves l s m t :=
  fun p no => (store p (fun w => no (.inl w))).trans (h p (fun w => no (.inr w)))

theorem Preserves.input (h : Preserves l s m n) (v : Frame l s) : Unchanged m n l.input := by
  intro p hit
  apply h p
  rintro (d|w|a)
  · exact v.inputOut p ⟨hit,d⟩
  · exact v.inputWork p ⟨hit,w⟩
  · exact v.inputStack p ⟨a,hit⟩

theorem Frame.loop_borrow (v : Frame l s) (inside : Within child s) (small : k ≤ 4)
    (h : BlsMillerLoop.borrowed (l.loop k) child a) : internal l s a := by
  rcases h with q|p|w|c
  · exact .inl (v.queue_in small _ q)
  · exact .inl (v.temp_in _ p)
  · exact .inl (v.pool_in _ w)
  · exact .inr (inside _ c)

theorem Frame.loop_write (v : Frame l s) (inside : Within child s) (hk : 0 < k) (small : k ≤ 4)
    (h : BlsMillerLoop.written (l.loop k) child a) : internal l s a :=
  v.loop_borrow inside small (h.borrow (v.loop_valid hk small))

theorem Access.miller (h : Access l s read write) (fit : child.Valid) (inside : Within child s)
    (hk : 0 < k) (small : k ≤ 4) : BlsMillerLoop.Access (l.loop k) child read write :=
  ⟨h.frame.loop_frame fit inside hk small,
   fun p g => h.reads p (.inr (.inr (h.frame.loop_borrow inside small g))),
   fun p g => h.writes p (.inr (h.frame.loop_write inside hk small g))⟩

theorem Frame.loop_keep {c : Stack} (v : Frame l s) (inside : Within c.full s) (hk : 0 < k)
    (small : k ≤ 4) (h : BlsMillerLoop.Preserves (l.loop k) c m n) : Keeps l s m n :=
  fun p no => h p (fun hit => no (v.loop_write inside hk small hit))

theorem Frame.acc_before (v : Frame l s) (offset width : Nat) (lo : 576 ≤ offset)
    (hi : offset + width ≤ 4608) (pos : 0 < width) :
    (record l.work).Disjoint (slice l.scratch offset width) := by
  have d := slices_disjoint l.scratch 0 576 offset width v.scratch lo hi (by decide) pos
  simpa only [slice,Layout.scratch,BitVec.add_zero,record] using d

theorem Frame.loop_acc {c : Stack} (v : Frame l s) (inside : Within c.full s) (hk : 0 < k)
    (small : k ≤ 4) (h : BlsMillerLoop.Preserves (l.loop k) c m n) : Unchanged m n (record l.work) := by
  intro p hit
  apply h p
  intro wr
  rcases wr.borrow (v.loop_valid hk small) with q|f|w|a
  · exact v.acc_before 1152 (576*k) (by decide) (by omega) (by omega) p ⟨hit,q⟩
  · exact v.acc_before 576 576 (by decide) (by decide) (by decide) p ⟨hit,f⟩
  · exact v.acc_before 3456 1056 (by decide) (by decide) (by decide) p ⟨hit,w⟩
  · exact v.scratchStack p ⟨inside p a,l.acc_in p hit⟩

#print axioms Keeps.refl
#print axioms Keeps.trans
#print axioms Keeps.input
#print axioms Keeps.output
#print axioms Keeps.publish
#print axioms Preserves.input
#print axioms Frame.loop_borrow
#print axioms Frame.loop_write
#print axioms Access.miller
#print axioms Frame.loop_keep
#print axioms Frame.acc_before
#print axioms Frame.loop_acc

end Crypto.BlsPairingCheck
