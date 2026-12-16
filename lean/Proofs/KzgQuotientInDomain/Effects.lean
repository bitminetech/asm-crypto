import Proofs.KzgQuotientInDomain.Arithmetic

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice_inside regionSlices_disjoint)
open Crypto.Kzg.BatchInverse (Stack slot FieldCall Outside Stored residue scalar_same)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Cryptography.Bls (Fr)

variable {r : Request} {f : Stack} {i : Nat} {m n k u v : Arm64.Memory} {op : Field}
  {z w p y a b x : Fr} {ws ps vs : List Fr} {d : Region}

theorem keep (h : Layout r f) (stable : Outside f.area m n)
    (live : ∀ q, d.Contains q → r.live q) : Holds d m n :=
  fun q hq => stable q (h.apart q (live q hq))

theorem temporary_effect (h : Layout r f) (run : FieldCall f (temp f) m n a) :
    Outside f.area m n := run.localOnly h.good h.good.blocks.2.2.2.1

theorem accumulator_effect (h : Layout r f) (run : FieldCall f (acc f) m n a) :
    Outside f.area m n := by
  apply run.localOnly h.good
  rw [acc_eq]
  exact h.good.inside _ _ (by have := h.good.fits;unfold Stack.bytes;omega)

theorem Pending.subtract (s : Pending r z m i (w::ws)) (f : Stack) :
    Inputs r f i .sub m z w := ⟨s.point,s.input.head⟩

theorem Pending.multiply (s : Pending r z m i (w::ws)) (h : Layout r f)
    (sub : Applied r f i .sub m n z w) : Inputs r f i .mul n z (z-w) := by
  have point := keep (d := r.point) h (temporary_effect h sub) (fun _ hp => .inl (.inl hp))
  exact ⟨(point.residue_eq h.valid.z rfl).trans s.point,sub.result⟩

theorem build_factor (h : Layout r f) (hi : i < 4096)
    (sub : Applied r f i .sub m n z w) (mul : Applied r f i .mul n k z (z-w)) :
    FactorStep r z w m k i := by
  have first := temporary_effect h sub
  have stable (q : Address) (live : r.live q) (skip : ¬(slot r.factors i).Contains q) :
      k.cells q = m.cells q :=
    (mul.unchanged q (mt (h.child q) (h.apart q live)) skip).trans (first q (h.apart q live))
  have inside : ∀ q, (slot r.factors i).Contains q → r.factors.Contains q :=
    regionSlice_inside _ _ _ h.valid.factors (by change 32*i+32 ≤ 131072;omega)
  have separate : r.roots.Disjoint r.factors :=
    regionSlices_disjoint _ _ _ _ _ h.valid.work (by decide) (by change 131072+131072 ≤ 393216;decide)
  refine ⟨?_,?_,?_,mul.result,?_⟩
  · exact fun q hp => stable q (.inl (.inl hp))
      (fun hit => h.valid.fixed q (.inl hp) (.inl (h.valid.factorPart q (inside q hit))))
  · exact fun q hp => stable q (.inr (.inl (h.valid.rootPart q hp)))
      (fun hit => separate q ⟨hp,inside q hit⟩)
  · exact Prefix.store h.valid.factors (by change 32 * i+32 ≤ 131072;omega)
      (fun q hq => stable q (.inr (.inl (h.valid.factorPart q hq))))
  · exact fun q hp => stable q (.inl hp)
      (fun hit => h.valid.fixed q hp (.inl (h.valid.factorPart q (inside q hit))))

theorem Accumulator.difference (s : Accumulator r z y a m i ws (p::ps) vs) (f : Stack) :
    Inputs r f i .diff m p y := ⟨s.poly.head,s.value⟩

theorem Accumulator.scale (s : Accumulator r z y a m i (w::ws) (p::ps) vs) (h : Layout r f)
    (diff : Applied r f i .diff m n p y) :
    Inputs r f i .scale n (p-y) w := by
  have same := keep (d := r.roots) h (temporary_effect h diff)
    (fun q hq => .inr (.inl (h.valid.rootPart q hq)))
  have len := s.length
  exact ⟨diff.result,(s.roots.keep h.valid.roots (by rw [len];exact le_rfl) same).head⟩

theorem Accumulator.weight (s : Accumulator r z y a m i (w::ws) (p::ps) (x::vs)) (h : Layout r f)
    (diff : Applied r f i .diff m n p y) (scale : Applied r f i .scale n k (p-y) w) :
    Inputs r f i .weight k ((p-y)*w) x := by
  have same := keep (d := r.reciprocals) h
    ((temporary_effect h diff).trans (accumulator_effect h scale))
    (fun q hq => .inr (.inl (h.valid.inversePart q hq)))
  exact ⟨scale.result,(s.weights.keep h.valid.reciprocals
    (by rw [← s.diagonal.length_eq,s.length];exact le_rfl) same).head⟩

theorem Accumulator.add (s : Accumulator r z y a m i ws ps vs) (h : Layout r f)
    (diff : Applied r f i .diff m n p y) (scale : Applied r f i .scale n k (p-y) w)
    (weight : Applied r f i .weight k u ((p-y)*w) x) :
    Inputs r f i .add u a (((p-y)*w)*x) := by
  have same := keep (d := r.dest) h
    (((temporary_effect h diff).trans (accumulator_effect h scale)).trans (temporary_effect h weight))
    (fun _ hp => .inr (.inr hp))
  exact ⟨(same.residue_eq h.valid.result rfl).trans s.saved,weight.result⟩

#print axioms build_factor
end Crypto.Kzg.QuotientInDomain
