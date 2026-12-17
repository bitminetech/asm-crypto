import Proofs.KzgG1Fft.Index
import Proofs.KzgBatchInverse.Scratch

set_option autoImplicit false
namespace Crypto.Kzg.G1Fft
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack flip_disjoint disjoint_part slot_aligned Scratch)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside regionSlices_disjoint)

def available (r : Request) (f : Stack) (p : Address) := r.live p ∨ f.area.Contains p

/-- x86 saves the two destination pointers below the point workspace. -/
def bias (f : Stack) := if f.saved = 48 then 16 else 0
def localSlot (f : Stack) (d n : Nat) : Region := ⟨f.low + BitVec.ofNat 64 (bias f+d),n⟩
def mulSlot (f : Stack) := localSlot f 0 144
def buffer (f : Stack) := localSlot f 144 144
def scalar (f : Stack) := localSlot f 288 32
def factor (r : Request) (c : Cursor) := Crypto.Kzg.BatchInverse.slot r.roots c.root
def loSlot (r : Request) (c : Cursor) := pointSlot r.state c.lo
def hiSlot (r : Request) (c : Cursor) := pointSlot r.state c.hi

structure Layout (r : Request) (f : Stack) : Prop where
  valid : r.Valid
  aligned : r.Aligned
  good : f.Good
  stack : f.low.toNat % 16 = 0
  apart : ∀ p, r.live p → ¬f.area.Contains p
  fits : bias f + 320 + f.saved ≤ f.caller

structure Block (r : Request) (f : Stack) (a : Region) (n : Nat) : Prop where
  valid : a.Valid
  width : a.bytes = n
  aligned : a.base.toNat % 8 = 0
  readable : ∀ p, a.Contains p → available r f p
  above : a.Disjoint f.callee

structure Dest (r : Request) (f : Stack) (a : Region) (n : Nat) : Prop extends Block r f a n where
  writable : ∀ p, a.Contains p → r.writable p ∨ f.area.Contains p
  saved : a.Disjoint f.savedArea

variable {r : Request} {f : Stack} {a b : Region} {i n : Nat} {c : Cursor}

theorem Block.avoid (h : Block r f a n) (k : Scratch f b) : b.Disjoint a :=
  fun p hp => h.above p ⟨hp.2,k.inside p hp.1⟩

theorem local_eq (f : Stack) (d n : Nat) :
    localSlot f d n = f.part (f.child + (bias f+d)) n := (f.base _ _).symm

namespace Layout

theorem saved (h : Layout r f) : ∀ p, f.savedArea.Contains p → f.area.Contains p :=
  h.good.inside _ _ (by have := h.good.fits;unfold Stack.bytes;omega)

theorem child (h : Layout r f) : ∀ p, f.callee.Contains p → f.area.Contains p :=
  h.good.inside _ _ (by unfold Stack.bytes;omega)

theorem external (h : Layout r f) (ok : a.Valid) (w : a.bytes = n)
    (align : a.base.toNat % 8 = 0) (live : ∀ p, a.Contains p → r.live p) :
    Block r f a n :=
  ⟨ok,w,align,fun p hp => .inl (live p hp),
    fun p hit => h.apart p (live p hit.1) (h.child p hit.2)⟩

theorem data (h : Layout r f) (hi : i < r.n) : Dest r f (pointSlot r.state i) 144 := by
  have live := h.valid.dataSlot hi
  have valid : (pointSlot r.state i).Valid :=
    regionSlice_valid _ _ _ h.valid.state (by change 144*i+144 ≤ 144*r.n;omega)
  refine ⟨h.external valid rfl ?_ (fun p hp => .inr (live p hp)),fun p hp => .inl (live p hp),
    fun p hit => h.apart p (.inr (live p hit.1)) (h.saved p hit.2)⟩
  simp only [pointSlot,Crypto.HMACSHA256.regionSlice,Request.state,BitVec.toNat_add,BitVec.toNat_ofNat]
  have := h.aligned.1
  omega

theorem root (h : Layout r f) (ok : c.Valid r.k) : Block r f (factor r c) 32 :=
  h.external (regionSlice_valid _ _ _ h.valid.roots (by
    have ht : c.root < r.n := ok.root
    change 32*c.root+32 ≤ 32*r.n
    omega)) rfl (slot_aligned _ h.aligned.2.2 _) (fun p hp => .inl (h.valid.root ok.root p hp))

theorem localBlock (h : Layout r f) (d n : Nat) (align : d % 8 = 0) (fits : d+n ≤ 320) :
    Dest r f (localSlot f d n) n := by
  have bound := h.fits
  rw [local_eq]
  have lim : f.child+(bias f+d)+n ≤ f.bytes := by unfold Stack.bytes;omega
  have inside := h.good.inside _ _ lim
  refine ⟨⟨h.good.extent _ _ lim,rfl,?_,fun p hp => .inr (inside p hp),
    flip_disjoint (h.good.separate 0 f.child _ _ (by omega) lim)⟩,
    fun p hp => .inr (inside p hp),h.good.separate _ _ _ _ ?_ ?_⟩
  · rw [Stack.base]
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    have := h.stack
    unfold bias
    split <;> omega
  all_goals unfold Stack.bytes;omega

theorem temp (h : Layout r f) : Dest r f (mulSlot f) 144 := h.localBlock 0 144 rfl (by decide)
theorem work (h : Layout r f) : Dest r f (buffer f) 144 := h.localBlock 144 144 rfl (by decide)
theorem key (h : Layout r f) : Dest r f (scalar f) 32 := h.localBlock 288 32 rfl (by decide)

theorem inside (h : Layout r f) (d n : Nat) (fit : d+n ≤ 320) :
    ∀ p, (localSlot f d n).Contains p → f.area.Contains p := by
  rw [local_eq]
  exact h.good.inside _ _ (by have := h.fits;unfold Stack.bytes;omega)

theorem separate (h : Layout r f) (d n e m : Nat) (ord : d+n ≤ e) (fit : e+m ≤ 320) :
    (localSlot f d n).Disjoint (localSlot f e m) := by
  rw [local_eq,local_eq]
  exact h.good.separate _ _ _ _ (by omega) (by have := h.fits;unfold Stack.bytes;omega)

theorem disjoint (h : Layout r f) (d n : Nat) (fit : d+n ≤ 320)
    (live : ∀ p, a.Contains p → r.live p) : (localSlot f d n).Disjoint a :=
  fun p hit => h.apart p (live p hit.2) (h.inside d n fit p hit.1)

theorem away (h : Layout r f) (d n : Nat) (fit : d+n ≤ 320) (hi : i < r.n) :
    (localSlot f d n).Disjoint (pointSlot r.state i) :=
  h.disjoint d n fit (fun p hp => .inr (h.valid.dataSlot hi p hp))

end Layout
end Crypto.Kzg.G1Fft
