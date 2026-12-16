import Proofs.KzgFft.Layout
import Proofs.KzgBatchInverse.Scratch

set_option autoImplicit false
namespace Crypto.Kzg.Fft
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack slot flip_disjoint Scratch)

structure Coords where
  lo : Nat
  hi : Nat
  root : Nat

structure Coords.Valid (i : Coords) (n : Nat) : Prop where
  lo : i.lo < n
  hi : i.hi < n
  root : i.root < n
  order : i.lo < i.hi

def pair (n m h j : Nat) (inv : Bool) : Coords :=
  ⟨low h j, high h j, rootIndex n (twiddle m h j) inv⟩

theorem pair_valid {n m h j : Nat} (size : n = m * (2*h)) (hj : j < m*h) (inv : Bool) :
    (pair n m h j inv).Valid n :=
  ⟨low_lt size hj,high_lt size hj,rootIndex_lt ⟨_,root_lt size hj⟩ inv,
    Nat.lt_add_of_pos_right (width_pos hj)⟩

inductive Field where
  | mul | sub | add | double | scale
  deriving DecidableEq

namespace Field

def left (r : Request) (f : Stack) (i : Coords) : Field → Region
  | .mul => slot r.state i.hi
  | .sub | .add | .scale => slot r.state i.lo
  | .double => temp f

def right (r : Request) (f : Stack) (i : Coords) : Field → Region
  | .mul => slot r.roots i.root
  | .sub | .add | .double => temp f
  | .scale => acc f

def dest (r : Request) (f : Stack) (i : Coords) : Field → Region
  | .mul | .scale => temp f
  | .sub => slot r.state i.hi
  | .add | .double => acc f

def Legal (i : Coords) (n : Nat) : Field → Prop
  | .double => True
  | .scale => i.lo < n
  | _ => i.Valid n

end Field

structure Triple (r : Request) (f : Stack) (l b d : Region) : Prop where
  x : Block r f l
  y : Block r f b
  z : Output r f d
  first : d.Disjoint l
  second : d.Disjoint b

abbrev Operands (r : Request) (f : Stack) (i : Coords) (op : Field) :=
  Triple r f (op.left r f i) (op.right r f i) (op.dest r f i)

variable {r : Request} {f : Stack} {i : Coords} {a b : Region} {j : Nat}

theorem Block.avoid (h : Block r f a) (k : Scratch f b) : b.Disjoint a :=
  fun p hp => h.above p ⟨hp.2,k.inside p hp.1⟩

namespace Layout

theorem link_aligned (l : Layout r f) : (f.low - 8#64).toNat % 16 = 8 := by
  have h := l.stack
  rw [BitVec.toNat_sub,BitVec.toNat_ofNat]
  omega

theorem locals (h : Layout r f) (live : ∀ p, a.Contains p → r.live p) :
    (temp f).Disjoint a ∧ (acc f).Disjoint a := by
  rw [temp_eq,acc_eq]
  have := h.good.fits
  constructor <;> intro p hit <;> exact h.apart p (live p hit.2)
    (h.good.inside _ _ (by unfold Stack.bytes;omega) p hit.1)

theorem state (h : Layout r f) (hj : j < r.n) : Output r f (slot r.state j) :=
  ⟨h.externalSlot h.valid.state rfl h.aligned.1 (fun _ hp => .inr hp) hj,
    fun p hp => .inl (h.valid.dataSlot hj p hp),
    fun p hp => h.apart p (.inr (h.valid.dataSlot hj p hp.1)) (h.saved p hp.2)⟩

theorem root (h : Layout r f) (hj : j < r.n) : Block r f (slot r.roots j) :=
  h.externalSlot h.valid.roots rfl h.aligned.2.2.1 (fun _ hp => .inl (.inl hp)) hj

theorem state_apart (h : Layout r f) (hj : j < r.n) :
    (temp f).Disjoint (slot r.state j) ∧ (acc f).Disjoint (slot r.state j) :=
  h.locals (fun p hp => .inr (h.valid.dataSlot hj p hp))

theorem root_apart (h : Layout r f) (hj : j < r.n) :
    (temp f).Disjoint (slot r.roots j) ∧ (acc f).Disjoint (slot r.roots j) :=
  h.locals (fun p hp => .inl (h.valid.root hj p hp))

theorem blocks (h : Layout r f) (op : Field) (hi : op.Legal i r.n) : Operands r f i op := by
  have t := h.temporary
  have s := h.accumulator
  cases op with
  | mul =>
    change i.Valid r.n at hi
    exact ⟨(h.state hi.hi).toBlock,h.root hi.root,t,
      (h.state_apart hi.hi).1,(h.root_apart hi.root).1⟩
  | sub =>
    change i.Valid r.n at hi
    exact ⟨(h.state hi.lo).toBlock,t.toBlock,h.state hi.hi,
      flip_disjoint (h.valid.below hi.order hi.hi),flip_disjoint (h.state_apart hi.hi).1⟩
  | add =>
    change i.Valid r.n at hi
    exact ⟨(h.state hi.lo).toBlock,t.toBlock,s,(h.state_apart hi.lo).2,flip_disjoint h.split⟩
  | double => exact ⟨t.toBlock,t.toBlock,s,flip_disjoint h.split,flip_disjoint h.split⟩
  | scale =>
    change i.lo < r.n at hi
    exact ⟨(h.state hi).toBlock,s.toBlock,t,(h.state_apart hi).1,h.split⟩

end Layout
#print axioms Layout.blocks
end Crypto.Kzg.Fft
