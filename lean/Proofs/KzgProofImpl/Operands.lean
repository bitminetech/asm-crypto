import Proofs.KzgProofImpl.Layout
import Proofs.KzgG1Lincomb.Layout
import Proofs.KzgBatchInverse.Operands

set_option autoImplicit false
namespace Crypto.Kzg.ProofImpl
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack slot flip_disjoint disjoint_part slot_aligned)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside regionSlices_disjoint)

def available (r : Request) (f : Stack) (p : Address) := r.live p ∨ f.area.Contains p

structure Layout (r : Request) (f : Stack) : Prop where
  valid : r.Valid
  aligned : r.Aligned
  good : G1Lincomb.FrameFit f
  stack : f.low.toNat % 16 = 0
  apart : ∀ p, r.live p → ¬f.area.Contains p

structure Block (r : Request) (f : Stack) (a : Region) : Prop where
  valid : a.Valid
  width : a.bytes = 32
  aligned : a.base.toNat % 8 = 0
  readable : ∀ p, a.Contains p → available r f p
  above : a.Disjoint f.callee

structure Output (r : Request) (f : Stack) (a : Region) : Prop extends Block r f a where
  writable : ∀ p, a.Contains p → r.writable p ∨ f.area.Contains p
  saved : a.Disjoint f.savedArea

variable {r : Request} {f : Stack} {a : Region} {i : Nat}

namespace Layout

theorem saved (h : Layout r f) : ∀ p, f.savedArea.Contains p → f.area.Contains p :=
  h.good.inside _ _ (by have := h.good.fits;unfold Stack.bytes;omega)

theorem child (h : Layout r f) : ∀ p, f.callee.Contains p → f.area.Contains p :=
  h.good.inside _ _ (by unfold Stack.bytes;omega)

theorem external (h : Layout r f) (ok : a.Valid) (w : a.bytes = 32)
    (align : a.base.toNat % 8 = 0) (live : ∀ p, a.Contains p → r.live p) :
    Block r f a :=
  ⟨ok,w,align,fun p hp => .inl (live p hp),
    fun p hit => h.apart p (live p hit.1) (h.child p hit.2)⟩

theorem externalSlot (h : Layout r f) (ok : a.Valid) (w : a.bytes = 131072)
    (align : a.base.toNat % 8 = 0) (live : ∀ p, a.Contains p → r.live p) (hi : i < 4096) :
    Block r f (slot a i) :=
  h.external (regionSlice_valid _ _ _ ok (by omega)) rfl (slot_aligned _ align _)
    (fun p hp => live p (regionSlice_inside _ _ _ ok (by omega) p hp))

theorem writeSlot (h : Layout r f) (ok : a.Valid) (w : a.bytes = 131072)
    (align : a.base.toNat % 8 = 0) (live : ∀ p, a.Contains p → r.writable p) (hi : i < 4096) :
    Output r f (slot a i) := by
  have keep (p) (hp : (slot a i).Contains p) : r.writable p :=
    live p (regionSlice_inside _ _ _ ok (by omega) p hp)
  exact ⟨h.externalSlot ok w align (fun p hp => .inr (live p hp)) hi,fun p hp => .inl (keep p hp),
    fun p hit => h.apart p (.inr (keep p hit.1)) (h.saved p hit.2)⟩

end Layout

inductive Site
  | shift | den | batch | scale
  deriving DecidableEq

inductive Field
  | shift | den | scale
  deriving DecidableEq

namespace Field
def site : Field → Site
  | .shift => .shift
  | .den => .den
  | .scale => .scale

def left (r : Request) (_ : Stack) (i : Nat) : Field → Region
  | .shift => slot r.input i
  | .den => slot r.roots i
  | .scale => slot r.shifted i

def right (r : Request) (_ : Stack) (i : Nat) : Field → Region
  | .shift => r.value
  | .den => r.point
  | .scale => slot r.inverses i

def dest (r : Request) (_ : Stack) (i : Nat) : Field → Region
  | .shift => slot r.shifted i
  | .den => slot r.denom i
  | .scale => slot r.quotient i
end Field

structure Operands (r : Request) (f : Stack) (i : Nat) (k : Field) : Prop where
  x : Block r f (k.left r f i)
  y : Block r f (k.right r f i)
  z : Output r f (k.dest r f i)
  first : (k.dest r f i).Disjoint (k.left r f i)
  second : (k.dest r f i).Disjoint (k.right r f i)

theorem Layout.blocks (h : Layout r f) (hi : i < 4096) (op : Field) : Operands r f i op := by
  have fits : 32*i+32 ≤ 131072 := by omega
  have input := regionSlice_inside _ _ _ h.valid.input fits
  have roots := regionSlice_inside _ _ _ h.valid.roots fits
  have shifted := regionSlice_inside _ _ _ h.valid.shifted fits
  have denom := regionSlice_inside _ _ _ h.valid.denom fits
  have inverse := regionSlice_inside _ _ _ h.valid.inverses fits
  have quotient := regionSlice_inside _ _ _ h.valid.quotient fits
  cases op with
  | shift =>
    refine ⟨h.externalSlot h.valid.input rfl h.aligned.input (fun p x => .inl (.inr (.inr x))) hi,
      h.external h.valid.value rfl h.aligned.value (fun p x => .inr (.inr (.inr x))),
      h.writeSlot h.valid.shifted rfl h.aligned.shifted (fun p x => .inl (h.valid.shifted_inside p x)) hi,
      fun p x => ?_,fun p x => ?_⟩
    · exact h.valid.fixed p (.inr (.inr (input p x.2))) (.inl (h.valid.shifted_inside p (shifted p x.1)))
    · exact h.valid.scratchValue p ⟨h.valid.shifted_inside p (shifted p x.1),x.2⟩
  | den =>
    refine ⟨h.externalSlot h.valid.roots rfl h.aligned.roots
      (fun p x => .inr (.inl (h.valid.roots_inside p x))) hi,
      h.external h.valid.point rfl h.aligned.point (fun p x => .inl (.inr (.inl x))),
      h.writeSlot h.valid.denom rfl h.aligned.denom (fun p x => .inl (h.valid.denom_inside p x)) hi,
      fun p x => ?_,fun p x => ?_⟩
    · exact h.valid.roots_denom p ⟨roots p x.2,denom p x.1⟩
    · exact h.valid.fixed p (.inr (.inl x.2)) (.inl (h.valid.denom_inside p (denom p x.1)))
  | scale =>
    refine ⟨h.externalSlot h.valid.shifted rfl h.aligned.shifted
      (fun p x => .inr (.inl (h.valid.shifted_inside p x))) hi,
      h.externalSlot h.valid.inverses rfl h.aligned.inverses
        (fun p x => .inr (.inl (h.valid.inverses_inside p x))) hi,
      h.writeSlot h.valid.quotient rfl h.aligned.quotient
        (fun p x => .inl (h.valid.quotient_inside p x)) hi,
      fun p x => ?_,fun p x => ?_⟩
    · exact h.valid.shifted_quotient p ⟨shifted p x.2,quotient p x.1⟩
    · exact h.valid.inverses_quotient p ⟨inverse p x.2,quotient p x.1⟩

#print axioms Layout.blocks
end Crypto.Kzg.ProofImpl
