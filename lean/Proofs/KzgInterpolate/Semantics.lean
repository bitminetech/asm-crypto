import Proofs.KzgInterpolate.Answer
import Proofs.KzgCosetFft.Semantics
import Proofs.Borrow

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
namespace Crypto.Kzg.Interpolate
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (words words_length residue)
open Crypto.Kzg.QuotientInDomain (get_words)
open Crypto.Kzg.Fft (Canonical cells)
open Crypto.Kzg.FrInverse (decodeValue encodeValue encoded_canonical)
open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.RootsOfUnity (Prefix outputRegion)

def shift (v : List Nat) (h : Nat) :=
  (ShiftVals.referenceResidues v.toArray (inverseShift h)).toList

theorem shift_lookup (v : List Nat) (h : Nat) (i : Nat) :
    (shift v h)[i]? = v[i]?.map fun a =>
      encodeValue (decodeValue a * Fr.powNat (decodeValue (inverseShift h)) i) := by
  simpa [shift] using ShiftVals.reference_index v.toArray (inverseShift h) i

def Shifted (r : Region) (x : Nat) (m t : Arm64.Memory) :=
  ∀ i, i < 64 → cells r t i =
    encodeValue (decodeValue (cells r m i) * Fr.powNat (decodeValue (inverseShift x)) i)

variable {r a b k : Region} {m u t v : Arm64.Memory} {x : Nat}
theorem Shifted.canonical (h : Shifted r x m t) : Canonical r t 64 :=
  fun i hi => (h i hi).trans_lt (encoded_canonical _)

theorem Shifted.output (h : Shifted r x m t) :
    words r t 0 64 = shift (words r m 0 64) x := by
  apply List.ext_getElem?
  intro i
  rw [shift_lookup]
  by_cases fit : i < 64
  · rw [List.getElem?_eq_getElem (by simpa [words_length] using fit),
        List.getElem?_eq_getElem (by simpa [words_length] using fit), Option.map_some,
        get_words _ _ _ _ _ fit, get_words _ _ _ _ _ fit, Nat.zero_add]
    exact congrArg some (h i fit)
  · rw [List.getElem?_eq_none (by simpa [words_length] using Nat.le_of_not_lt fit),
        List.getElem?_eq_none (by simpa [words_length] using Nat.le_of_not_lt fit)]
    rfl


structure ScaledInput (r a b k : Region) (m u : Arm64.Memory) : Prop extends Answer r a m u where
  factor : residue u k.base = inverseShift (residue m b.base)

structure Complete (r a b k : Region) (m t : Arm64.Memory) : Prop where
  matchSpec : reference (words r m 0 64) (residue m b.base) = .ok (words r t 0 64)
  canonical : Canonical r t 64
  roots : Prefix t a.base 64 64
  factor : residue t k.base = inverseShift (residue m b.base)

theorem Answer.canonical (h : Answer r a m u) : Canonical r u 64 := by
  apply CosetFft.canonical_of_words
  rw [h.coefficients,Crypto.Kzg.Interpolate.coefficients]
  intro x hx
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
  exact encoded_canonical y

theorem factor_kept (valid : k.Valid) (size : 32 ≤ k.bytes)
    (keep : ∀ p, k.Contains p → t.cells p = u.cells p) :
    residue t k.base = residue u k.base :=
  congrArg Crypto.P256.ModAdd.Words.value (FrPow.RISCV64.block_read_same k valid size keep)

theorem ScaledInput.complete {q : Address}
    (h : ScaledInput r (outputRegion q 64) b k m u)
    (op : Shifted r (residue m b.base) u t)
    (table : (outputRegion q 64).Valid) (slot : k.Valid) (size : 32 ≤ k.bytes)
    (keep : ∀ p, (outputRegion q 64).Contains p ∨ k.Contains p → t.cells p = u.cells p) :
    Complete r (outputRegion q 64) b k m t := by
  refine ⟨?_,op.canonical,prefix_cells table h.roots (fun p hp => keep p (.inl hp)),
    (factor_kept slot size (fun p hp => keep p (.inr hp))).trans h.factor⟩
  rw [interpolate _ _ (words_length _ _ _ _),op.output,h.coefficients]
  rfl

def promoted (sc : BorrowScope) (k : Region) : BorrowScope where
  shared p := sc.shared p ∧ ¬k.Contains p
  exclusive p := sc.exclusive p ∨ k.Contains p

theorem promoted_held {sc : BorrowScope} {p : Address} (h : sc.protected p) : (promoted sc k).protected p := by
  by_cases hit : k.Contains p
  · exact .inr (.inr hit)
  exact h.imp (fun x => ⟨x,hit⟩) Or.inl

theorem promoted_access {sc : BorrowScope} {e : AccessEvent} (h : CallAccess sc e) : CallAccess (promoted sc k) e :=
  ⟨fun p hit => promoted_held (h.1 p hit),fun p hit => .inl (h.2.1 p hit),h.2.2⟩

theorem promoted_environment {sc : BorrowScope} {e : AccessEvent} (h : EnvironmentAccess sc e)
    (owned : ∀ p, k.Contains p → ¬e.reads p) (held : ∀ p, k.Contains p → sc.protected p) :
    EnvironmentAccess (promoted sc k) e := by
  have sub (p : Address) (hit : (promoted sc k).protected p) : sc.protected p :=
    hit.elim (fun h => .inl h.1) (fun h => h.elim Or.inr (held p))
  exact ⟨fun p g => g.elim (h.1 p) (owned p),fun p g => h.2.1 p (sub p g),
    fun p g => h.2.2.1 p (sub p g),fun p g => h.2.2.2 p (sub p g)⟩

end Crypto.Kzg.Interpolate
