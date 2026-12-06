import Proofs.BlsFp2Inverse.ValueFlow
import Proofs.HMACSHA256.RegionSlice

namespace Crypto.BlsFp2Inverse

open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)

structure Layout where
  input : Address
  output : Address
  temporary : Address

def inputArea (l : Layout) : Region := ⟨l.input, 96⟩
def outputArea (l : Layout) : Region := ⟨l.output, 96⟩
def temporaryArea (l : Layout) : Region := ⟨l.temporary, 96⟩

def Slot.area (l : Layout) : Slot → Region
  | .input n => regionSlice (inputArea l) n 48
  | .output n => regionSlice (outputArea l) n 48
  | .temporary n => regionSlice (temporaryArea l) n 48

def Slot.tracked : Slot → Prop
  | .input n | .output n | .temporary n => n = 0 ∨ n = 48

instance (slot : Slot) : Decidable slot.tracked := by
  cases slot <;> unfold Slot.tracked <;> infer_instance

theorem tracked_destination (site : Site) : site.destination.tracked := by cases site <;> decide

theorem tracked_source (site : Site) (slot : Slot) (found : slot ∈ site.sources) : slot.tracked := by
  cases site <;> simp only [Site.sources, List.mem_cons, List.not_mem_nil, or_false] at found <;>
    first | (rcases found with rfl | rfl <;> decide) | (subst slot; decide)

def Slot.storage (l : Layout) : Slot → Region
  | .input _ => inputArea l
  | .temporary _ => temporaryArea l
  | .output _ => outputArea l

structure Layout.Valid (l : Layout) : Prop where
  input : (inputArea l).Valid
  output : (outputArea l).Valid
  temporary : (temporaryArea l).Valid
  inputOutput : (inputArea l).Disjoint (outputArea l)
  inputTemporary : (inputArea l).Disjoint (temporaryArea l)
  outputTemporary : (outputArea l).Disjoint (temporaryArea l)

theorem slot_valid {l : Layout} (h : l.Valid) (s : Slot) (tracked : s.tracked) :
    (s.area l).Valid := by
  cases s <;> simp only [Slot.tracked] at tracked
  · exact regionSlice_valid _ _ _ h.input (by change _ + 48 ≤ 96; omega)
  · exact regionSlice_valid _ _ _ h.temporary (by change _ + 48 ≤ 96; omega)
  · exact regionSlice_valid _ _ _ h.output (by change _ + 48 ≤ 96; omega)

theorem slot_inside {l : Layout} (h : l.Valid) (s : Slot) (tracked : s.tracked) (p : Address) :
    (s.area l).Contains p → (s.storage l).Contains p := by
  cases s <;> simp only [Slot.tracked] at tracked
  · exact regionSlice_inside _ _ _ h.input (by change _ + 48 ≤ 96; omega) p
  · exact regionSlice_inside _ _ _ h.temporary (by change _ + 48 ≤ 96; omega) p
  · exact regionSlice_inside _ _ _ h.output (by change _ + 48 ≤ 96; omega) p

theorem slots_apart {l : Layout} (h : l.Valid) (a b : Slot)
    (aTracked : a.tracked) (bTracked : b.tracked) (apart : a ≠ b) :
    (a.area l).Disjoint (b.area l) := by
  have within (r : Region) (valid : r.Valid) (size : r.bytes = 96)
      (offset : Nat) (known : offset = 0 ∨ offset = 48) :
      ∀ p, (regionSlice r offset 48).Contains p → r.Contains p :=
    regionSlice_inside _ _ _ valid (by omega)
  have separate (r : Region) (valid : r.Valid) (size : r.bytes = 96) (x y : Nat)
      (hx : x = 0 ∨ x = 48) (hy : y = 0 ∨ y = 48) (ne : x ≠ y) :
      (regionSlice r x 48).Disjoint (regionSlice r y 48) := by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact False.elim (ne rfl)
    · exact regionSlices_disjoint r 0 48 48 48 valid (by decide) (by omega)
    · exact fun p hit => regionSlices_disjoint r 0 48 48 48 valid (by decide) (by omega) p hit.symm
    · exact False.elim (ne rfl)
  have input := within (inputArea l) h.input rfl
  have output := within (outputArea l) h.output rfl
  have work := within (temporaryArea l) h.temporary rfl
  cases a <;> cases b <;> simp only [Slot.tracked, Slot.area] at *
  · exact separate _ h.input rfl _ _ aTracked bTracked (fun eq => apart (congrArg Slot.input eq))
  · exact disjoint_subsets h.inputTemporary (input _ aTracked) (work _ bTracked)
  · exact disjoint_subsets h.inputOutput (input _ aTracked) (output _ bTracked)
  · exact fun p hit => disjoint_subsets h.inputTemporary (input _ bTracked) (work _ aTracked) p hit.symm
  · exact separate _ h.temporary rfl _ _ aTracked bTracked (fun eq => apart (congrArg Slot.temporary eq))
  · exact fun p hit => disjoint_subsets h.outputTemporary (output _ bTracked) (work _ aTracked) p hit.symm
  · exact fun p hit => disjoint_subsets h.inputOutput (input _ bTracked) (output _ aTracked) p hit.symm
  · exact disjoint_subsets h.outputTemporary (output _ aTracked) (work _ bTracked)
  · exact separate _ h.output rfl _ _ aTracked bTracked (fun eq => apart (congrArg Slot.output eq))

theorem child_apart {l : Layout} (h : l.Valid) (site : Site) (source : Slot)
    (found : source ∈ site.sources) : (site.destination.area l).Disjoint (source.area l) :=
  slots_apart h _ _ (tracked_destination site) (tracked_source site source found)
    (fun eq => child_output_disjoint site (eq.symm ▸ found))

end Crypto.BlsFp2Inverse
