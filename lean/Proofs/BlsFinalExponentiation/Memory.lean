import Proofs.BlsFinalExponentiation.Plan
import Proofs.BlsFp12CyclotomicPow.ARMValues

namespace Crypto.BlsFinalExponentiation

open Crypto.Baseline (Region)
open Crypto.BlsFp12Conjugate (Word slice slice_valid slice_inside slices_disjoint)
open Crypto.BlsFp6Neg (readFp6)
open Crypto.BlsFp12Mul (whole element values isCanonical toFp12 fromFp12
  fp6_bytes_agree coefficient_valid coefficient_inside)
open Crypto.BlsFp12CyclotomicPow.ARM64 (values_canonical values_recover canonical_values)
open EthLib.Cryptography.Bls (Fp12)

structure Layout where
  input : Word
  result : Word
  work : Word
  table : Word
  child : Region

def Layout.scratch (l : Layout) : Region := ⟨l.work, 2880⟩
def Layout.constants (l : Layout) : Region := ⟨l.table, 24⟩

def Argument.base (l : Layout) : Argument → Word
  | .data .input => l.input
  | .data .result => l.result
  | .data _ => l.work
  | .exponent _ => l.table

def Argument.address (l : Layout) (a : Argument) : Word := a.base l + BitVec.ofNat 64 a.offset

def Slot.address (l : Layout) (i : Slot) := (Argument.data i).address l
def Slot.region (l : Layout) (i : Slot) : Region := whole (i.address l)
def Exponent.region (l : Layout) (e : Exponent) : Region := ⟨(Argument.exponent e).address l, 8⟩

@[simp] theorem input_address (l : Layout) : Slot.input.address l = l.input := by
  simp [Slot.address, Argument.address, Argument.base, Argument.offset]

@[simp] theorem output_address (l : Layout) : Slot.result.address l = l.result := by
  simp [Slot.address, Argument.address, Argument.base, Argument.offset]

structure Layout.Valid (l : Layout) : Prop where
  input : (whole l.input).Valid
  result : (whole l.result).Valid
  work : l.scratch.Valid
  table : l.constants.Valid
  separate : (whole l.result).Disjoint (whole l.input)
  workInput : l.scratch.Disjoint (whole l.input)
  workResult : l.scratch.Disjoint (whole l.result)
  childInput : l.child.Disjoint (whole l.input)
  childResult : l.child.Disjoint (whole l.result)
  childWork : l.child.Disjoint l.scratch

theorem Slot.work_eq {l : Layout} {i : Slot} (hi : i ≠ .input) (hr : i ≠ .result) :
    i.region l = slice l.scratch (Argument.data i).offset 576 := by
  cases i <;> first | rfl | contradiction

theorem Slot.offset_ok (i : Slot) : (Argument.data i).offset + 576 ≤ 2880 := by
  cases i <;> decide

theorem Slot.inside {l : Layout} (hl : l.Valid) {i : Slot} (hi : i ≠ .input) (hr : i ≠ .result) :
    ∀ p, (i.region l).Contains p → l.scratch.Contains p := by
  rw [work_eq hi hr]
  exact slice_inside _ _ _ hl.work i.offset_ok (by decide)

theorem Slot.valid {l : Layout} (hl : l.Valid) (i : Slot) : (i.region l).Valid := by
  by_cases hi : i = .input
  · simpa [hi, region] using hl.input
  by_cases hr : i = .result
  · simpa [hr, region] using hl.result
  rw [work_eq hi hr]
  exact slice_valid _ _ _ hl.work i.offset_ok (by decide)

theorem Slot.child_disjoint {l : Layout} (hl : l.Valid) (i : Slot) : l.child.Disjoint (i.region l) := by
  by_cases hi : i = .input
  · simpa [hi, region] using hl.childInput
  by_cases hr : i = .result
  · simpa [hr, region] using hl.childResult
  exact fun p h => hl.childWork p ⟨h.1, inside hl hi hr p h.2⟩

private theorem work_spaced (i j : Slot) (hi : i ≠ .input) (hr : i ≠ .result)
    (hj : j ≠ .input) (hs : j ≠ .result) (hne : i ≠ j) :
    (Argument.data i).offset + 576 ≤ (Argument.data j).offset ∨
    (Argument.data j).offset + 576 ≤ (Argument.data i).offset := by
  cases i <;> cases j <;> first | contradiction | decide

theorem Slot.apart {l : Layout} (hl : l.Valid) {i j : Slot} (hne : i ≠ j) :
    (i.region l).Disjoint (j.region l) := by
  intro p h
  obtain ⟨u,v⟩ := h
  by_cases hi : i = .input
  · subst i
    simp only [region,input_address] at u
    by_cases hs : j = .result
    · subst j
      simp only [region,output_address] at v
      exact hl.separate p ⟨v,u⟩
    exact hl.workInput p ⟨inside hl (Ne.symm hne) hs p v,u⟩
  by_cases hr : i = .result
  · subst i
    simp only [region,output_address] at u
    by_cases hj : j = .input
    · subst j
      simp only [region,input_address] at v
      exact hl.separate p ⟨u,v⟩
    exact hl.workResult p ⟨inside hl hj (Ne.symm hne) p v,u⟩
  by_cases hj : j = .input
  · subst j
    simp only [region,input_address] at v
    exact hl.workInput p ⟨inside hl hi hr p u,v⟩
  by_cases hs : j = .result
  · subst j
    simp only [region,output_address] at v
    exact hl.workResult p ⟨inside hl hi hr p u,v⟩
  rw [work_eq hi hr] at u
  rw [work_eq hj hs] at v
  rcases work_spaced i j hi hr hj hs hne with ij | ji
  · exact slices_disjoint _ _ _ _ _ hl.work ij j.offset_ok (by decide) (by decide) p ⟨u,v⟩
  · exact slices_disjoint _ _ _ _ _ hl.work ji i.offset_ok (by decide) (by decide) p ⟨v,u⟩

def Holds (l : Layout) (m : Arm64.Memory) (v : Values) : Prop :=
  ∀ i a, v i = some a → values m (i.address l) = fromFp12 a

theorem initial_holds (l : Layout) (m : Arm64.Memory) (can : isCanonical m l.input) :
    Holds l m (initial (toFp12 (element m l.input))) := by
  intro i a h
  by_cases hi : i = .input
  · subst i
    have eq := Option.some.inj h
    rw [input_address, ← eq]
    exact canonical_values m l.input can
  simp [initial, hi] at h

theorem values_agree {m n : Arm64.Memory} {p : Word} (fit : (whole p).Valid)
    (same : ∀ q, (whole p).Contains q → m.cells q = n.cells q) :
    values m p = values n p := by
  have h (i : Fin 2) := fp6_bytes_agree m n (coefficient_valid fit i)
    (fun q qIn => same q (coefficient_inside fit i q qIn))
  unfold values
  rw [show readFp6 m p = readFp6 n p by simpa [BlsFp12Mul.coefficientAt] using h 0]
  rw [show readFp6 m (p + 288#64) = readFp6 n (p + 288#64) from h 1]

theorem Holds.store {l : Layout} (hl : l.Valid) {m n : Arm64.Memory} {v : Values}
    (h : Holds l m v) (site : Site)
    (written : ∀ a, site.eval v = some a → values n (site.dst.address l) = fromFp12 a)
    (frame : ∀ p, ¬l.child.Contains p → ¬(site.dst.region l).Contains p → n.cells p = m.cells p) :
    Holds l n (site.store v) := by
  intro i a ha
  by_cases eq : i = site.dst
  · subst i
    exact written a (by simpa [Site.store] using ha)
  refine (values_agree (Slot.valid hl i) ?_).trans (h i a (by simpa [Site.store, eq] using ha))
  exact fun p hp => frame p (fun hc => Slot.child_disjoint hl i p ⟨hc,hp⟩)
    (fun hd => Slot.apart hl eq p ⟨hp,hd⟩)

end Crypto.BlsFinalExponentiation
