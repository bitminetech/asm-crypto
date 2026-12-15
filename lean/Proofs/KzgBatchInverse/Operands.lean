import Proofs.KzgBatchInverse.Effects
import Proofs.KzgBatchInverse.Site

namespace Crypto.Kzg.BatchInverse
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice)

def available (r : Request) (f : Stack) (p : Address) :=
  r.shared p ∨ r.dest.Contains p ∨ f.area.Contains p

structure Layout (r : Request) (f : Stack) : Prop extends Space r f where
  aligned : r.Aligned
  stack : f.low.toNat % 16 = 0

structure Block (r : Request) (f : Stack) (a : Region) : Prop where
  valid : a.Valid
  width : a.bytes = 32
  aligned : a.base.toNat % 8 = 0
  readable : ∀ p, a.Contains p → available r f p
  away : f.callee.Disjoint a

structure ProductArgs (r : Request) (f : Stack) (left right dest : Region) : Prop where
  x : Block r f left
  y : Block r f right
  z : Block r f dest
  inside : ∀ p, dest.Contains p → f.area.Contains p
  first : dest.Disjoint left
  second : dest.Disjoint right
  saved : dest.Disjoint f.savedArea

variable {r : Request} {f : Stack} {i : Nat} {a b d : Region}

theorem flip_disjoint (h : a.Disjoint b) : b.Disjoint a :=
  fun p hit => h p ⟨hit.2,hit.1⟩

theorem disjoint_part (h : a.Disjoint b) (sub : ∀ p, d.Contains p → a.Contains p) : d.Disjoint b :=
  fun p hit => h p ⟨sub p hit.1,hit.2⟩

theorem slot_aligned (a : Region) (h : a.base.toNat % 8 = 0) (i : Nat) :
    (slot a i).base.toNat % 8 = 0 := by
  simp only [slot,regionSlice,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

namespace Layout

theorem product (l : Layout r f) : Block r f f.product := by
  have g := l.good.blocks
  exact ⟨g.1,rfl,by change f.low.toNat % 8 = 0; have := l.stack; omega,
    fun p h => .inr (.inr (g.2.2.2.1 p h)),l.good.isolated.2.1⟩

theorem inverse (l : Layout r f) : Block r f f.inverse := by
  have g := l.good.blocks
  refine ⟨g.2.1,rfl,?_,fun p h => .inr (.inr (g.2.2.2.2.1 p h)),l.good.isolated.2.2.1⟩
  have := l.stack
  simp only [Stack.inverse,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem source (l : Layout r f) (hi : i < r.count) : Block r f (slot r.source i) :=
  ⟨l.valid.src hi,rfl,slot_aligned r.source l.aligned.1 i,
    fun p h => .inl (l.valid.reads hi p h),disjoint_part (flip_disjoint (l.src hi)) l.good.isolated.1⟩

theorem output (l : Layout r f) (hi : i < r.count) : Block r f (slot r.dest i) :=
  ⟨l.valid.dst hi,rfl,slot_aligned r.dest l.aligned.2.2 i,
    fun p h => .inr (.inl (l.valid.writes hi p h)),disjoint_part (flip_disjoint (l.dst hi)) l.good.isolated.1⟩

theorem forward (l : Layout r f) (hi : i < r.count) :
    ProductArgs r f f.product (slot r.source i) f.inverse := by
  have g := l.good.blocks
  exact ⟨l.product,l.source hi,l.inverse,g.2.2.2.2.1,flip_disjoint g.2.2.1,
    disjoint_part (flip_disjoint (l.src hi)) g.2.2.2.2.1,g.2.2.2.2.2.2⟩

theorem emit (l : Layout r f) (hi : i < r.count) :
    ProductArgs r f (slot r.dest i) f.inverse f.product := by
  have g := l.good.blocks
  exact ⟨l.output hi,l.inverse,l.product,g.2.2.2.1,disjoint_part (flip_disjoint (l.dst hi)) g.2.2.2.1,
    g.2.2.1,g.2.2.2.2.2.1⟩

theorem suffix (l : Layout r f) (hi : i < r.count) :
    ProductArgs r f f.inverse (slot r.source i) f.product := by
  have g := l.good.blocks
  exact ⟨l.inverse,l.source hi,l.product,g.2.2.2.1,g.2.2.1,
    disjoint_part (flip_disjoint (l.src hi)) g.2.2.2.1,g.2.2.2.2.2.1⟩

end Layout

theorem Block.transfer (h : Block r f a) {m n : Arm64.Memory} (saved : Outside f.callee m n) :
    residue n a.base = residue m a.base := saved.other h.valid h.width h.away

theorem Stack.Good.low_room (h : f.Good) : f.child ≤ f.low.toNat := by
  have room := h.room
  unfold Stack.bytes at room
  have lim := f.top.isLt
  rw [Stack.low,BitVec.toNat_sub,BitVec.toNat_ofNat]
  omega

end Crypto.Kzg.BatchInverse
