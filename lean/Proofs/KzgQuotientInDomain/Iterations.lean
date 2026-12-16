import Proofs.KzgQuotientInDomain.Effects

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack slot FieldCall Outside Stored residue)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Cryptography.Bls (Fr)

variable {r : Request} {f : Stack} {i : Nat} {m n k u v b : Arm64.Memory}
  {z w p y a x : Fr} {ws ps vs : List Fr}

theorem build_term (h : Layout r f)
    (diff : Applied r f i .diff m n p y)
    (scale : Applied r f i .scale n k (p-y) w)
    (weight : Applied r f i .weight k u ((p-y)*w) x)
    (add : Applied r f i .add u v a (((p-y)*w)*x))
    (copy : Stored r.dest v b (residue v (acc f).base)) : Term r y a w p x m b := by
  have upstream := (((temporary_effect h diff).trans (accumulator_effect h scale)).trans
    (temporary_effect h weight)).trans (accumulator_effect h add)
  have shared (q : Address) (hp : r.shared q) : b.cells q = m.cells q :=
    (copy.frame q (fun hit => h.valid.fixed q hp (.inr hit))).trans (upstream q (h.apart q (.inl hp)))
  have scratch (q : Address) (hp : r.scratch.Contains q) : b.cells q = m.cells q :=
    (copy.frame q (fun hit => h.valid.apart q ⟨hp,hit⟩)).trans (upstream q (h.apart q (.inr (.inl hp))))
  exact ⟨fun q hp => shared q (.inr (.inr hp)),fun q hp => scratch q (h.valid.rootPart q hp),
    fun q hp => shared q (.inr (.inl hp)),fun q hp => scratch q (h.valid.inversePart q hp),
    copy.result.trans add.result⟩

theorem FactorStep.tick (step : FactorStep r z w m n i) (h : Layout r f) (hi : i < 4096)
    (latch : Outside f.area n k) : FactorStep r z w m k i := by
  have eq (j : Nat) (hj : j < 4096) :
      residue k (slot r.factors j).base = residue n (slot r.factors j).base := by
    have block := h.factor hj
    exact latch.other block.valid rfl (fun q hit =>
      h.apart q (.inr (.inl (h.valid.factorPart q (Crypto.HMACSHA256.regionSlice_inside _ _ _
        h.valid.factors (by change 32*j+32 ≤ 131072;omega) q hit.2)))) hit.1)
  refine ⟨step.point.trans (keep h latch (fun _ hp => .inl (.inl hp))),
    step.roots.trans (keep h latch (fun q hq => .inr (.inl (h.valid.rootPart q hq)))),
    fun j hj => (eq j (by omega)).trans (step.prior j hj),(eq i ?_).trans step.product,
    fun p hp => (latch p (h.apart p (.inl hp))).trans (step.shared p hp)⟩
  omega

theorem Term.tick (step : Term r y a w p x m n) (h : Layout r f)
    (latch : Outside f.area n k) : Term r y a w p x m k := by
  have same := keep (d := r.dest) h latch (fun _ hp => .inr (.inr hp))
  exact ⟨step.value.trans (keep h latch (fun _ hp => .inl (.inr (.inr hp)))),
    step.roots.trans (keep h latch (fun q hq => .inr (.inl (h.valid.rootPart q hq)))),
    step.poly.trans (keep h latch (fun _ hp => .inl (.inr (.inl hp)))),
    step.weights.trans (keep h latch (fun q hq => .inr (.inl (h.valid.inversePart q hq)))),
    (same.residue_eq h.valid.result rfl).trans step.saved⟩

#print axioms build_term
end Crypto.Kzg.QuotientInDomain
