import Proofs.KzgG1Fft.Effects
import Proofs.KzgG1Fft.Apply

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Crypto.Kzg.G1Fft
open Crypto.Kzg.BatchInverse (Stack Outside)
open Crypto.BlsG1Double (readPoint)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Cryptography.Bls (Fr)

variable {r : Request} {f : Stack} {c : Cursor}
    {s m n t u w z y x : Arm64.Memory} {v : Sample} {a : Fr}

def sample (r : Request) (c : Cursor) (s : Arm64.Memory) (a : Fr) : Sample :=
  ⟨cells r.state s c.lo,cells r.state s c.hi,a⟩

theorem begin_pair (l : Layout r f) (hc : c.Valid r.k)
    (can : Canonical r.state s r.n) (curve : Curve r.state s r.n) (localOnly : Outside f.area s m)
    (a : Fr) :
    HasPoint m (loSlot r c) (sample r c s a).lo ∧ HasPoint m (hiSlot r c) (sample r c s a).hi := by
  have atIndex (i : Nat) (hi : i < r.n) : HasPoint s (pointSlot r.state i) (cells r.state s i) :=
    ⟨can i hi,rfl,curve i hi⟩
  exact ⟨(atIndex _ hc.lo).move (state_same l localOnly hc.lo),
    (atIndex _ hc.hi).move (state_same l localOnly hc.hi)⟩

theorem pair_result (l : Layout r f) (hc : c.Valid r.k)
    (can : Canonical r.state s r.n) (localOnly : Outside f.area s m)
    (a₀ : Applied r f c .canonical m n v) (a₁ : Applied r f c .mul n t v)
    (a₂ : Applied r f c .neg t u v) (a₃ : Applied r f c .diff u w v)
    (a₄ : Applied r f c .sum w z v) (copy : Copied (buffer f) (loSlot r c) z y)
    (last : Outside f.area y x) (eq : v = sample r c s a) :
    Canonical r.state x r.n ∧ Updated r.n c.half c.j (cells r.state s) (cells r.state x) a := by
  have before := localOnly.trans ((a₀.frame.localOnly l (l.inside 288 32 (by decide))).trans
    ((a₁.frame.localOnly l (l.inside 0 144 (by decide))).trans
      (a₂.frame.localOnly l (l.inside 144 144 (by decide)))))
  have after := a₄.frame.localOnly l (l.inside 144 144 (by decide))
  have kept (i : Nat) (hi : i < r.n) (ne : i ≠ c.lo) :
      readPoint x (pointSlot r.state i).base = readPoint w (pointSlot r.state i).base := by
    have sep := l.valid.separate hc.lo hi (Ne.symm ne)
    exact (state_same l last hi).trans ((same_point (l.data hi).valid rfl (fun p hp =>
      copy.frame p (fun hit => sep p ⟨hit,hp⟩))).trans (state_same l after hi))
  have other (i : Nat) (hi : i < r.n) (lo : i ≠ c.lo) (hi' : i ≠ c.hi) :
      readPoint x (pointSlot r.state i).base = readPoint s (pointSlot r.state i).base :=
    (kept i hi lo).trans ((a₃.frame.other (l.data hi).toBlock
      (l.valid.separate hc.hi hi (Ne.symm hi'))).trans (state_same l before hi))
  have high : HasPoint w (hiSlot r c) (v.lo.add v.term.neg) := a₃.result
  have low : HasPoint z (buffer f) (v.lo.add v.term) := a₄.result
  have difference := high.move (kept c.hi hc.hi (Nat.ne_of_lt c.order).symm)
  have sum : HasPoint x (loSlot r c) (v.lo.add v.term) := by
    have e : readPoint x (loSlot r c).base = readPoint z (buffer f).base := (state_same l last hc.lo).trans copy.value
    exact ⟨by rw [e];exact low.canonical,by rw [e];exact low.value,low.curve⟩
  subst v
  refine ⟨?_,sum.value,difference.value,?_⟩
  · intro i hi
    by_cases hlo : i = c.lo
    · subst i;exact sum.canonical
    by_cases hhi : i = c.hi
    · subst i;exact difference.canonical
    rw [other i hi hlo hhi]
    exact can i hi
  · intro i hi hlo hhi
    exact congrArg Crypto.BlsG1Double.decode (other i hi hlo hhi)

#print axioms pair_result
end Crypto.Kzg.G1Fft
