import Proofs.KzgFft.Arithmetic

set_option autoImplicit false
namespace Crypto.Kzg.Fft
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack slot FieldCall residue Outside Stored flip_disjoint)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Cryptography.Bls (Fr)

variable {r : Request} {f : Stack} {i : Coords} {j : Nat} {a b x : Fr}
    {m n u v w : Arm64.Memory} {d : Region}

theorem temporary_effect (h : Layout r f) (run : FieldCall f (temp f) m n a) :
    Outside f.area m n := run.localOnly h.good h.good.blocks.2.2.2.1

theorem accumulator_effect (h : Layout r f) (run : FieldCall f (acc f) m n a) :
    Outside f.area m n := by
  apply run.localOnly h.good
  rw [acc_eq]
  exact h.good.inside _ _ (by have := h.good.fits;unfold Stack.bytes;omega)

theorem state_same (h : Layout r f) (stable : Outside f.area m n) (hj : j < r.n) :
    cells r.state n j = cells r.state m j :=
  stable.other (h.state hj).valid rfl
    (fun p hp => h.apart p (.inr (h.valid.dataSlot hj p hp.2)) hp.1)

theorem roots_same (h : Layout r f) (stable : Outside f.area m n) (hj : j < r.n) :
    cells r.roots n j = cells r.roots m j :=
  stable.other (h.root hj).valid rfl
    (fun p hp => h.apart p (.inl (h.valid.root hj p hp.2)) hp.1)

theorem sub_inputs (h : Layout r f) (hi : i.Valid r.n)
    (lo : cells r.state m i.lo = encodeValue a) (mul : FieldCall f (temp f) m n b) :
    Inputs r f i .sub n a b :=
  ⟨(state_same h (temporary_effect h mul) hi.lo).trans lo,mul.result⟩

theorem add_inputs (h : Layout r f) (hi : i.Valid r.n)
    (inSub : Inputs r f i .sub m a b) (sub : Applied r f i .sub m n a b) :
    Inputs r f i .add n a b := by
  have p := h.blocks .sub (i := i) hi
  exact ⟨(sub.other p.x.valid p.x.width (flip_disjoint p.x.above) p.first).trans inSub.left,
    (sub.other p.y.valid p.y.width (flip_disjoint p.y.above) p.second).trans inSub.right⟩

structure Butterfly (r : Request) (i : Coords) (m n : Arm64.Memory) (a b : Fr) : Prop where
  sum : cells r.state n i.lo = encodeValue (a+b)
  difference : cells r.state n i.hi = encodeValue (a-b)
  other : ∀ j, j < r.n → j ≠ i.lo → j ≠ i.hi → cells r.state n j = cells r.state m j

theorem butterfly (h : Layout r f) (hi : i.Valid r.n)
    (mul : FieldCall f (temp f) m n b) (sub : Applied r f i .sub n u a b)
    (add : Applied r f i .add u v a b)
    (copy : Stored (slot r.state i.lo) v w (residue v (acc f).base)) : Butterfly r i m w a b := by
  have stable := accumulator_effect h add
  have kept (j : Nat) (hj : j < r.n) (ne : j ≠ i.lo) :
      cells r.state w j = cells r.state u j :=
    (copy.frame.other (h.state hj).valid rfl (h.valid.separate hi.lo hj (Ne.symm ne))).trans
      (state_same h stable hj)
  refine ⟨copy.result.trans add.result,(kept _ hi.hi (Nat.ne_of_lt hi.order).symm).trans sub.result,?_⟩
  intro j hj l t
  have p := h.state hj
  exact (kept _ hj l).trans ((sub.other p.valid rfl (flip_disjoint p.above)
    (h.valid.separate hi.hi hj (Ne.symm t))).trans (state_same h (temporary_effect h mul) hj))

theorem scale_kept (h : Layout r f) (hi : i.lo < r.n)
    (mul : Applied r f i .scale m n a b)
    (copy : Stored (slot r.state i.lo) n u (residue n (temp f).base)) :
    residue u (acc f).base = residue m (acc f).base := by
  have p := h.accumulator
  exact (copy.frame.other p.valid rfl (flip_disjoint (h.state_apart hi).2)).trans
    (mul.other p.valid rfl (flip_disjoint p.above) h.split)

theorem scale_advance {ys : Vector Fr (2^r.k)} (h : Layout r f) (hi : i.lo < r.n)
    (part : PartialNormalize ys i.lo (cells r.state m))
    (mul : Applied r f i .scale m n ys[i.lo] (scale r.k))
    (copy : Stored (slot r.state i.lo) n u (residue n (temp f).base)) :
    PartialNormalize ys (i.lo+1) (cells r.state u) := by
  refine part.advance hi (copy.result.trans mul.result) ?_
  intro j hj ne
  exact (copy.frame.other (h.state hj).valid rfl (h.valid.separate hi hj (Ne.symm ne))).trans
    (state_same h (temporary_effect h mul) hj)

#print axioms butterfly
#print axioms scale_advance
end Crypto.Kzg.Fft
