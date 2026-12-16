import Proofs.KzgQuotientInDomain.Batch
import Proofs.KzgBatchInverse.Operands

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack slot flip_disjoint disjoint_part slot_aligned)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside regionSlices_disjoint)

def available (r : Request) (f : Stack) (p : Address) := r.live p ∨ f.area.Contains p

structure Layout (r : Request) (f : Stack) : Prop where
  valid : r.Valid
  aligned : r.Aligned
  good : f.Good
  stack : f.low.toNat % 16 = 0
  apart : ∀ p, r.live p → ¬f.area.Contains p
  offset : (f.caller - f.saved) % 8 = 0

def temp (f : Stack) := f.product
def acc (f : Stack) : Region := ⟨f.low + BitVec.ofNat 64 (f.caller-f.saved-32),32⟩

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

theorem acc_eq (f : Stack) :
    acc f = f.part (f.child + (f.caller-f.saved-32)) 32 := (f.base _ _).symm

theorem temp_eq (f : Stack) : temp f = f.part (f.child + 0) 32 := by
  rw [Stack.base]
  simp [temp,BatchInverse.Stack.product]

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

theorem localBlock (h : Layout r f) (d : Nat) (align : d % 8 = 0) (fits : d+32+f.saved ≤ f.caller) :
    Output r f (f.part (f.child+d) 32) := by
  have lim : f.child+d+32 ≤ f.bytes := by unfold Stack.bytes;omega
  have inside := h.good.inside _ _ lim
  refine ⟨⟨h.good.extent _ _ lim,rfl,?_,fun p hp => .inr (inside p hp),
    flip_disjoint (h.good.separate 0 f.child _ _ (by omega) lim)⟩,
    fun p hp => .inr (inside p hp),h.good.separate _ _ _ _ ?_ ?_⟩
  · rw [Stack.base]
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    have := h.stack
    omega
  all_goals unfold Stack.bytes;omega

theorem temporary (h : Layout r f) : Output r f (temp f) := by
  rw [temp_eq]
  exact h.localBlock 0 rfl (by have := h.good.fits;omega)

theorem accumulator (h : Layout r f) : Output r f (acc f) := by
  rw [acc_eq]
  have := h.good.fits
  exact h.localBlock _ (by have := h.offset;omega) (by omega)

theorem split (h : Layout r f) : (temp f).Disjoint (acc f) := by
  rw [temp_eq,acc_eq]
  have := h.good.fits
  exact h.good.separate _ _ _ _ (by omega) (by unfold Stack.bytes;omega)

end Layout
end Crypto.Kzg.QuotientInDomain
