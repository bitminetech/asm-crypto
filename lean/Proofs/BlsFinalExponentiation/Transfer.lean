import Proofs.BlsFinalExponentiation.Memory
import Proofs.BlsFinalExponentiation.CallSites
import Reference.BlsFp12ConjugateEthLib
import Reference.BlsFp12Frobenius
import Reference.BlsFp12Inverse

namespace Crypto.BlsFinalExponentiation

open Crypto.BlsFp12Conjugate (Word Value)
open Crypto.BlsFp12Mul (whole element values isCanonical toFp12 fromFp12)
open Crypto.BlsFp12CyclotomicPow (ValidBase)
open Crypto.BlsFp12CyclotomicPow.ARM64 (values_canonical values_recover)
open EthLib.Cryptography.Bls (Fp12)

def Site.expected (s : Site) (l : Layout) (m : Arm64.Memory) : Value :=
  let a := element m (s.src.address l)
  match s.op with
  | .inverse => BlsFp12Inverse.reference a
  | .conjugate => BlsFp12Conjugate.ethlibReference a
  | .multiply r => BlsFp12Mul.reference a (element m (r.address l))
  | .frobenius => BlsFp12Frobenius.reference a
  | .power e => BlsFp12CyclotomicPow.reference a (BitVec.ofNat 64 e.value)

structure Site.Inputs (s : Site) (l : Layout) (m : Arm64.Memory) : Prop where
  mutable : s.dst ≠ .input
  separate : s.dst ≠ s.src
  canonical : isCanonical m (s.src.address l)
  second : ∀ r, s.op = .multiply r → s.dst ≠ r ∧ isCanonical m (r.address l)
  member : ∀ e, s.op = .power e → ValidBase (toFp12 (element m (s.src.address l)))

theorem Holds.read {l : Layout} {m : Arm64.Memory} {v : Values}
    (h : Holds l m v) (i : Slot) (ready : (v i).isSome = true) :
    isCanonical m (i.address l) ∧ v i = some (toFp12 (element m (i.address l))) := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp ready
  have hit := h i a ha
  exact ⟨values_canonical _ _ _ hit, by rw [values_recover _ _ _ hit, ha]⟩

theorem Holds.inputs {l : Layout} {m : Arm64.Memory} {v : Values}
    (h : Holds l m v) {s : Site} (ready : s.Ready v) : s.Inputs l m := by
  rcases ready with ⟨dst, apart, avail, req⟩
  obtain ⟨can, val⟩ := h.read s.src avail
  refine ⟨dst, apart, can, ?_, ?_⟩
  · intro r hr
    simp only [hr] at req
    exact ⟨req.1, (h.read _ req.2).1⟩
  · intro e he
    simp only [he] at req
    exact req _ val

set_option maxRecDepth 16000 in
theorem Holds.transfer {l : Layout} (hl : l.Valid) {m n : Arm64.Memory} {v : Values}
    (h : Holds l m v) {s : Site} (ready : s.Ready v)
    (written : values n (s.dst.address l) = s.expected l m)
    (frame : ∀ p, ¬l.child.Contains p → ¬(s.dst.region l).Contains p → n.cells p = m.cells p) :
    Holds l n (s.store v) := by
  refine h.store hl s ?_ frame
  intro a ha
  rcases ready with ⟨_, _, avail, req⟩
  have x := (h.read s.src avail).2
  rw [written]
  cases op : s.op with
  | multiply r =>
    simp only [op] at req
    have y := (h.read r req.2).2
    simp only [Site.eval, op, x, y, Option.bind_eq_bind, Option.bind_some, pure, Option.some.injEq] at ha
    subst a
    simp only [Site.expected, op]
    rfl
  | power e =>
    simp only [Site.eval, op, x, Option.bind_eq_bind, Option.bind_some, pure, Option.some.injEq] at ha
    subst a
    simp only [Site.expected, op, BlsFp12CyclotomicPow.reference, exponent_word]
  | inverse | conjugate | frobenius =>
    simp only [Site.eval, op, x, Option.bind_eq_bind, Option.bind_some, pure, Option.some.injEq] at ha
    subst a
    simp only [Site.expected, op]
    rfl

end Crypto.BlsFinalExponentiation
