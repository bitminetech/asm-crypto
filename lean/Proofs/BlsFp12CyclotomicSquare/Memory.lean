import Proofs.BlsFp12CyclotomicSquare.Plan
import Proofs.BlsFp6Neg.NestedMemory
import Proofs.BlsFp12Conjugate.RegionSlice

set_option autoImplicit false

namespace Crypto.BlsFp12CyclotomicSquare

open Crypto.Baseline (Region)
open Crypto.BlsFp6Neg (fp2Region)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.X25519.Add (Word)

structure Layout where
  result : Word
  input : Word
  work : Word
  child : Region

def Layout.resultRegion (l : Layout) : Region := ⟨l.result, 576⟩
def Layout.inputRegion (l : Layout) : Region := ⟨l.input, 576⟩
def Layout.workRegion (l : Layout) : Region := ⟨l.work, 768⟩

def Layout.inPlace (l : Layout) : Bool := l.result == l.input

structure Layout.Valid (l : Layout) : Prop where
  result : l.resultRegion.Valid
  input : l.inputRegion.Valid
  work : l.workRegion.Valid
  compatible : l.result = l.input ∨ l.resultRegion.Disjoint l.inputRegion
  workResult : l.workRegion.Disjoint l.resultRegion
  workInput : l.workRegion.Disjoint l.inputRegion
  childResult : l.child.Disjoint l.resultRegion
  childInput : l.child.Disjoint l.inputRegion
  childWork : l.child.Disjoint l.workRegion

def Operand.cover (l : Layout) : Operand → Region
  | .input _ => l.inputRegion
  | .scratch _ => l.workRegion

def Destination.cover (l : Layout) : Destination → Region
  | .output _ => l.resultRegion
  | .scratch _ => l.workRegion

def Operand.region (l : Layout) (a : Operand) : Region := slice (a.cover l) a.offset 96
def Destination.region (l : Layout) (d : Destination) : Region := slice (d.cover l) d.offset 96

def Operand.address (l : Layout) (a : Operand) : Word := (a.region l).base
def Destination.address (l : Layout) (d : Destination) : Word := (d.region l).base

theorem Operand.cover_valid {l : Layout} (fit : l.Valid) (a : Operand) : (a.cover l).Valid := by
  cases a
  · exact fit.input
  · exact fit.work

theorem Destination.cover_valid {l : Layout} (fit : l.Valid) (d : Destination) : (d.cover l).Valid := by
  cases d
  · exact fit.result
  · exact fit.work

theorem Operand.offset_fits (l : Layout) (a : Operand) : a.offset + 96 ≤ (a.cover l).bytes := by
  cases a with
  | input i => change 96 * i.val + 96 ≤ 576; omega
  | scratch i => change 96 * i.val + 96 ≤ 768; omega

theorem Destination.offset_fits (l : Layout) (d : Destination) : d.offset + 96 ≤ (d.cover l).bytes := by
  cases d with
  | output i => change 96 * i.val + 96 ≤ 576; omega
  | scratch i => change 96 * i.val + 96 ≤ 768; omega

theorem Operand.valid {l : Layout} (fit : l.Valid) (a : Operand) : (a.region l).Valid :=
  slice_valid _ _ _ (a.cover_valid fit) (a.offset_fits l) (by decide)

theorem Destination.valid {l : Layout} (fit : l.Valid) (d : Destination) : (d.region l).Valid :=
  slice_valid _ _ _ (d.cover_valid fit) (d.offset_fits l) (by decide)

theorem Operand.inside {l : Layout} (fit : l.Valid) (a : Operand) (p : Word) :
    (a.region l).Contains p → (a.cover l).Contains p :=
  slice_inside _ _ _ (a.cover_valid fit) (a.offset_fits l) (by decide) p

theorem Destination.inside {l : Layout} (fit : l.Valid) (d : Destination) (p : Word) :
    (d.region l).Contains p → (d.cover l).Contains p :=
  slice_inside _ _ _ (d.cover_valid fit) (d.offset_fits l) (by decide) p

theorem Operand.apart_child {l : Layout} (fit : l.Valid) (a : Operand) : l.child.Disjoint (a.region l) := by
  intro p ⟨cp, ap⟩
  have outer := a.inside fit p ap
  cases a
  · exact fit.childInput p ⟨cp, outer⟩
  · exact fit.childWork p ⟨cp, outer⟩

theorem Destination.apart_child {l : Layout} (fit : l.Valid) (d : Destination) : l.child.Disjoint (d.region l) := by
  intro p ⟨cp, dp⟩
  have outer := d.inside fit p dp
  cases d
  · exact fit.childResult p ⟨cp, outer⟩
  · exact fit.childWork p ⟨cp, outer⟩

private theorem distinct_slots {r : Region} {n : Nat} (valid : r.Valid) (size : 96 * n ≤ r.bytes)
    (i j : Fin n) (distinct : i ≠ j) :
    (slice r (96 * i.val) 96).Disjoint (slice r (96 * j.val) 96) := by
  have different : i.val ≠ j.val := fun h => distinct (Fin.ext h)
  have fi := i.isLt
  have fj := j.isLt
  rcases lt_or_gt_of_ne different with before | after
  · exact slices_disjoint _ _ _ _ _ valid (by omega) (by omega) (by decide) (by decide)
  · intro p overlap
    exact slices_disjoint _ _ _ _ _ valid (by omega) (by omega) (by decide) (by decide) p overlap.symm

theorem Destination.same_or_apart {l : Layout} (fit : l.Valid) (d : Destination) (a : Operand) :
    d.address l = a.address l ∨ (d.region l).Disjoint (a.region l) := by
  cases d with
  | output i =>
    cases a with
    | input j =>
      rcases fit.compatible with same | apart
      · have regions : l.resultRegion = l.inputRegion := by simp [Layout.resultRegion, Layout.inputRegion, same]
        by_cases index : i = j
        · left
          change (slice l.resultRegion _ 96).base = (slice l.inputRegion _ 96).base
          rw [regions, index]
          rfl
        · right
          change (slice l.resultRegion _ 96).Disjoint (slice l.inputRegion _ 96)
          rw [regions]
          exact distinct_slots fit.input (by change 96 * 6 ≤ 576; decide) i j index
      · right
        exact fun p ⟨dp, ap⟩ => apart p
          ⟨(Destination.output i).inside fit p dp, (Operand.input j).inside fit p ap⟩
    | scratch j =>
      right
      exact fun p ⟨dp, ap⟩ => fit.workResult p
        ⟨(Operand.scratch j).inside fit p ap, (Destination.output i).inside fit p dp⟩
  | scratch i =>
    cases a with
    | input j =>
      right
      exact fun p ⟨dp, ap⟩ => fit.workInput p
        ⟨(Destination.scratch i).inside fit p dp, (Operand.input j).inside fit p ap⟩
    | scratch j =>
      by_cases index : i = j
      · subst j
        exact Or.inl rfl
      · exact Or.inr (distinct_slots fit.work (by change 96 * 8 ≤ 768; decide) i j index)

theorem Destination.output_apart {l : Layout} (fit : l.Valid) (d : Destination) (i : Fin 6)
    (different : d ≠ .output i) : (d.region l).Disjoint ((Destination.output i).region l) := by
  cases d with
  | output j =>
    exact distinct_slots fit.result (by change 96 * 6 ≤ 576; decide) j i
      (fun eq => different (congrArg Destination.output eq))
  | scratch j =>
    exact fun p ⟨dp, op⟩ => fit.workResult p
      ⟨(Destination.scratch j).inside fit p dp, (Destination.output i).inside fit p op⟩

theorem Destination.scratch_apart {l : Layout} (fit : l.Valid) (d : Destination) (i : Fin 8)
    (different : d ≠ .scratch i) : (d.region l).Disjoint ((Operand.scratch i).region l) := by
  cases d with
  | output j =>
    exact fun p ⟨dp, ap⟩ => fit.workResult p
      ⟨(Operand.scratch i).inside fit p ap, (Destination.output j).inside fit p dp⟩
  | scratch j =>
    exact distinct_slots fit.work (by change 96 * 8 ≤ 768; decide) j i
      (fun eq => different (congrArg Destination.scratch eq))

theorem Destination.input_apart {l : Layout} (fit : l.Valid) (d : Destination) (i : Fin 6)
    (different : l.inPlace = false ∨ d ≠ .output i) : (d.region l).Disjoint ((Operand.input i).region l) := by
  cases d with
  | scratch j =>
    exact fun p ⟨dp, ip⟩ => fit.workInput p
      ⟨(Destination.scratch j).inside fit p dp, (Operand.input i).inside fit p ip⟩
  | output j =>
    rcases fit.compatible with same | apart
    · have regions : l.resultRegion = l.inputRegion := by simp [Layout.resultRegion, Layout.inputRegion, same]
      have ij : j ≠ i := by
        intro eq
        rcases different with separate | neq
        · simp [Layout.inPlace, same] at separate
        · exact neq (congrArg Destination.output eq)
      change (slice l.resultRegion _ 96).Disjoint (slice l.inputRegion _ 96)
      rw [regions]
      exact distinct_slots fit.input (by change 96 * 6 ≤ 576; decide) j i ij
    · exact fun p ⟨dp, ip⟩ => apart p
        ⟨(Destination.output j).inside fit p dp, (Operand.input i).inside fit p ip⟩

theorem same_output_input {l : Layout} (same : l.inPlace = true) (i : Fin 6) :
    (Destination.output i).address l = (Operand.input i).address l := by
  have pointer : l.result = l.input := beq_iff_eq.mp same
  change l.result + BitVec.ofNat 64 (96 * i.val) = l.input + BitVec.ofNat 64 (96 * i.val)
  rw [pointer]

theorem Operand.fp2Region_address (l : Layout) (a : Operand) : fp2Region (a.address l) = a.region l := rfl
theorem Destination.fp2Region_address (l : Layout) (d : Destination) : fp2Region (d.address l) = d.region l := rfl

end Crypto.BlsFp12CyclotomicSquare
