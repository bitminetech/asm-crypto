import Proofs.KzgEvaluate.Layout
import Proofs.KzgEvaluate.Site

set_option autoImplicit false
namespace Crypto.Kzg.Evaluate
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack slot flip_disjoint)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint)

inductive Field where
  | sub | scale | weight | add | minus | factor | finish
  deriving DecidableEq

namespace Field
def site : Field → Site
  | .sub => .sub
  | .scale => .scale
  | .weight => .weight
  | .add => .add
  | .minus => .minus
  | .factor => .factor
  | .finish => .finish

def left (r : Request) (f : Stack) (i : Nat) : Field → Region
  | .sub => r.point
  | .scale => slot r.input i
  | .weight | .minus | .finish => temp f
  | .add | .factor => r.dest

def right (r : Request) (f : Stack) (i : Nat) : Field → Region
  | .sub | .scale => slot r.roots i
  | .weight => slot r.reciprocals i
  | .add | .factor | .finish => acc f
  | .minus => slot r.roots 0

def dest (r : Request) (f : Stack) (i : Nat) : Field → Region
  | .sub => slot r.factors i
  | .scale | .add | .factor => temp f
  | .weight | .minus => acc f
  | .finish => r.dest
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
    Block r f r.point ∧ Block r f (slot r.input i) :=
  ⟨h.external h.valid.z rfl h.aligned.1 (fun _ hp => .inl (.inl hp)),
   h.externalSlot h.valid.poly rfl h.aligned.2.1 (fun _ hp => .inl (.inr hp)) hi⟩

theorem root (h : Layout r f) (hi : i < 4096) : Block r f (slot r.roots i) := by
  refine h.externalSlot h.valid.roots rfl ?_ (fun p hp => .inr (.inl (h.valid.rootPart p hp))) hi
  simpa [Request.roots,regionSlice,Request.scratch] using h.aligned.2.2.1

theorem inverse (h : Layout r f) (hi : i < 4096) : Block r f (slot r.reciprocals i) := by
  refine h.externalSlot h.valid.reciprocals rfl ?_ (fun p hp => .inr (.inl (h.valid.inversePart p hp))) hi
  have := h.aligned.2.2.1
  simp only [Request.reciprocals,regionSlice,Request.scratch,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem factor (h : Layout r f) (hi : i < 4096) : Output r f (slot r.factors i) := by
  have inside : ∀ p, (slot r.factors i).Contains p → r.writable p := fun p hp =>
    .inl (h.valid.factorPart p (regionSlice_inside _ _ _ h.valid.factors
      (by change 32*i+32 ≤ 131072;omega) p hp))
  refine ⟨h.externalSlot h.valid.factors rfl ?_ (fun p hp => .inr (.inl (h.valid.factorPart p hp))) hi,
    fun p hp => .inl (inside p hp),fun p hp => h.apart p (.inr (inside p hp.1)) (h.saved p hp.2)⟩
  have := h.aligned.2.2.1
  simp only [Request.factors,regionSlice,Request.scratch,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem result (h : Layout r f) : Output r f r.dest :=
  ⟨h.external h.valid.result rfl h.aligned.2.2.2 (fun _ hp => .inr (.inr hp)),
    fun _ hp => .inl (.inr hp),fun p hp => h.apart p (.inr (.inr hp.1)) (h.saved p hp.2)⟩

theorem locals (h : Layout r f) (live : ∀ p, a.Contains p → r.live p) :
    (temp f).Disjoint a ∧ (acc f).Disjoint a := by
  rw [temp_eq,acc_eq]
  have := h.good.fits
  constructor <;> intro p hit <;> exact h.apart p (live p hit.2)
    (h.good.inside _ _ (by unfold Stack.bytes;omega) p hit.1)

theorem blocks (h : Layout r f) (hi : i < 4096) (k : Field) : Operands r f i k := by
  obtain ⟨point,poly⟩ := h.inputs hi
  have roots := h.root hi
  have inv := h.inverse hi
  have t := h.temporary
  have s := h.accumulator
  have w : ∀ p, (slot r.roots i).Contains p → r.live p :=
    fun p hp => .inr (.inl (h.valid.rootPart p (regionSlice_inside _ _ _ h.valid.roots
      (by change 32*i+32 ≤ 131072;omega) p hp)))
  have output := h.locals (a := r.dest) (fun _ hp => .inr (.inr hp))
  cases k with
  | sub =>
    have inside : ∀ p, (slot r.factors i).Contains p → r.factors.Contains p :=
      regionSlice_inside _ _ _ h.valid.factors (by change 32*i+32 ≤ 131072;omega)
    have sep : r.roots.Disjoint r.factors :=
      regionSlices_disjoint _ _ _ _ _ h.valid.work (by decide) (by change 131072+131072 ≤ 393216;decide)
    exact ⟨point,roots,h.factor hi,
      fun p hp => h.valid.fixed p (.inl hp.2) (.inl (h.valid.factorPart p (inside p hp.1))),
      fun p hp => sep p ⟨regionSlice_inside _ _ _ h.valid.roots
        (by change 32*i+32 ≤ 131072;omega) p hp.2,inside p hp.1⟩⟩
  | scale =>
    refine ⟨poly,roots,t,(h.locals (a := slot r.input i) ?_).1,(h.locals w).1⟩
    exact fun p hp => .inl (.inr (regionSlice_inside _ _ _ h.valid.poly
      (by change 32*i+32 ≤ 131072;omega) p hp))
  | weight =>
    refine ⟨t.toBlock,inv,s,flip_disjoint h.split,(h.locals (a := slot r.reciprocals i) ?_).2⟩
    exact fun p hp => .inr (.inl (h.valid.inversePart p (regionSlice_inside _ _ _ h.valid.reciprocals
      (by change 32*i+32 ≤ 131072;omega) p hp)))
  | minus =>
    refine ⟨t.toBlock,h.root (i := 0) (by decide),s,flip_disjoint h.split,
      (h.locals (a := slot r.roots 0) ?_).2⟩
    exact fun p hp => .inr (.inl (h.valid.rootPart p (regionSlice_inside _ _ _ h.valid.roots
      (by change 32*0+32 ≤ 131072;decide) p hp)))
  | add | factor => exact ⟨h.result.toBlock,s.toBlock,t,output.1,h.split⟩
  | finish => exact ⟨t.toBlock,s.toBlock,h.result,flip_disjoint output.1,flip_disjoint output.2⟩

end Layout
#print axioms Layout.blocks
end Crypto.Kzg.Evaluate
