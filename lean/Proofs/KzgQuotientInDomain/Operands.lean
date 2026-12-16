import Proofs.KzgQuotientInDomain.Layout
import Proofs.KzgQuotientInDomain.Site

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack slot flip_disjoint)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)

inductive Field where
  | sub | mul | diff | scale | weight | add
  deriving DecidableEq

namespace Field
def site : Field → Site
  | .sub => .sub
  | .mul => .mul
  | .diff => .diff
  | .scale => .scale
  | .weight => .weight
  | .add => .add

def left (r : Request) (f : Stack) (i : Nat) : Field → Region
  | .sub | .mul => r.point
  | .diff => slot r.input i
  | .scale => temp f
  | .weight => acc f
  | .add => r.dest

def right (r : Request) (f : Stack) (i : Nat) : Field → Region
  | .sub | .scale => slot r.roots i
  | .mul | .add => temp f
  | .diff => r.value
  | .weight => slot r.reciprocals i

def dest (r : Request) (f : Stack) (i : Nat) : Field → Region
  | .sub | .diff | .weight => temp f
  | .mul => slot r.factors i
  | .scale | .add => acc f
end Field

structure Operands (r : Request) (f : Stack) (i : Nat) (k : Field) : Prop where
  x : Block r f (k.left r f i)
  y : Block r f (k.right r f i)
  z : Output r f (k.dest r f i)
  first : (k.dest r f i).Disjoint (k.left r f i)
  second : (k.dest r f i).Disjoint (k.right r f i)

variable {r : Request} {f : Stack} {i : Nat} {a : Region}
namespace Layout

theorem inputs (h : Layout r f) (hi : i < 4096) :
    Block r f r.point ∧ Block r f r.value ∧ Block r f (slot r.input i) :=
  ⟨h.external h.valid.z rfl h.aligned.1 (fun _ hp => .inl (.inl hp)),
   h.external h.valid.y rfl h.aligned.2.2.1 (fun _ hp => .inl (.inr (.inr hp))),
   h.externalSlot h.valid.poly rfl h.aligned.2.1 (fun _ hp => .inl (.inr (.inl hp))) hi⟩

theorem root (h : Layout r f) (hi : i < 4096) : Block r f (slot r.roots i) := by
  refine h.externalSlot h.valid.roots rfl ?_ (fun p hp => .inr (.inl (h.valid.rootPart p hp))) hi
  simpa [Request.roots,regionSlice,Request.scratch] using h.aligned.2.2.2.1

theorem inverse (h : Layout r f) (hi : i < 4096) : Block r f (slot r.reciprocals i) := by
  refine h.externalSlot h.valid.reciprocals rfl ?_ (fun p hp => .inr (.inl (h.valid.inversePart p hp))) hi
  have := h.aligned.2.2.2.1
  simp only [Request.reciprocals,regionSlice,Request.scratch,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem factor (h : Layout r f) (hi : i < 4096) : Output r f (slot r.factors i) := by
  have inside : ∀ p, (slot r.factors i).Contains p → r.writable p := fun p hp =>
    .inl (h.valid.factorPart p (regionSlice_inside _ _ _ h.valid.factors
      (by change 32*i+32 ≤ 131072;omega) p hp))
  refine ⟨h.externalSlot h.valid.factors rfl ?_ (fun p hp => .inr (.inl (h.valid.factorPart p hp))) hi,
    fun p hp => .inl (inside p hp),fun p hp => h.apart p (.inr (inside p hp.1)) (h.saved p hp.2)⟩
  have := h.aligned.2.2.2.1
  simp only [Request.factors,regionSlice,Request.scratch,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem result (h : Layout r f) : Output r f r.dest :=
  ⟨h.external h.valid.result rfl h.aligned.2.2.2.2 (fun _ hp => .inr (.inr hp)),
    fun _ hp => .inl (.inr hp),fun p hp => h.apart p (.inr (.inr hp.1)) (h.saved p hp.2)⟩

theorem locals (h : Layout r f) (live : ∀ p, a.Contains p → r.live p) :
    (temp f).Disjoint a ∧ (acc f).Disjoint a := by
  rw [temp_eq,acc_eq]
  have := h.good.fits
  constructor <;> intro p hit <;> exact h.apart p (live p hit.2)
    (h.good.inside _ _ (by unfold Stack.bytes;omega) p hit.1)

theorem blocks (h : Layout r f) (hi : i < 4096) (k : Field) : Operands r f i k := by
  obtain ⟨point,value,poly⟩ := h.inputs hi
  have roots := h.root hi
  have inv := h.inverse hi
  have t := h.temporary
  have s := h.accumulator
  have z : ∀ p, r.point.Contains p → r.live p := fun _ hp => .inl (.inl hp)
  have w : ∀ p, (slot r.roots i).Contains p → r.live p :=
    fun p hp => .inr (.inl (h.valid.rootPart p (regionSlice_inside _ _ _ h.valid.roots
      (by change 32*i+32 ≤ 131072;omega) p hp)))
  cases k with
  | sub => exact ⟨point,roots,t,(h.locals z).1,(h.locals w).1⟩
  | mul =>
    have factor : ∀ p, (slot r.factors i).Contains p → r.scratch.Contains p :=
      fun p hp => h.valid.factorPart p (regionSlice_inside _ _ _ h.valid.factors
        (by change 32*i+32 ≤ 131072;omega) p hp)
    exact ⟨point,t.toBlock,h.factor hi,fun p hp => h.valid.fixed p (.inl hp.2) (.inl (factor p hp.1)),
      flip_disjoint (h.locals (a := slot r.factors i) (fun p hp => .inr (.inl (factor p hp)))).1⟩
  | diff =>
    refine ⟨poly,value,t,(h.locals (a := slot r.input i) ?_).1,
      (h.locals (a := r.value) (fun _ hp => .inl (.inr (.inr hp)))).1⟩
    exact fun p hp => .inl (.inr (.inl (regionSlice_inside _ _ _ h.valid.poly
      (by change 32*i+32 ≤ 131072;omega) p hp)))
  | scale => exact ⟨t.toBlock,roots,s,flip_disjoint h.split,(h.locals w).2⟩
  | weight =>
    refine ⟨s.toBlock,inv,t,h.split,(h.locals (a := slot r.reciprocals i) ?_).1⟩
    exact fun p hp => .inr (.inl (h.valid.inversePart p (regionSlice_inside _ _ _ h.valid.reciprocals
      (by change 32*i+32 ≤ 131072;omega) p hp)))
  | add => exact ⟨h.result.toBlock,t.toBlock,s,
      (h.locals (a := r.dest) (fun _ hp => .inr (.inr hp))).2,flip_disjoint h.split⟩

end Layout
#print axioms Layout.blocks
end Crypto.Kzg.QuotientInDomain
