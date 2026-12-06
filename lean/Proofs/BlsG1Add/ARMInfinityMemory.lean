import Proofs.BlsG1Add.ARMInfinityStores
import Proofs.BlsG1Double.Representation
import Proofs.BlsG1Add.ARMSelectorLoop

set_option autoImplicit false

namespace Crypto.BlsG1Add.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.Poly1305 (Word)
open Crypto.BlsG1Double (pointRegion pointValue)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word read64_eq_of_cells)

def wordRegion (base : Word) (index : Fin 18) : Region :=
  slice (pointRegion base) (8*index.val) 8

theorem word_valid {base : Word} (valid : (pointRegion base).Valid) (i : Fin 18) :
    (wordRegion base i).Valid :=
  slice_valid _ _ _ valid (by change 8*i.val+8 ≤ 144; have := i.isLt; omega) (by decide)

theorem word_inside {base : Word} (valid : (pointRegion base).Valid) (i : Fin 18)
    (p : Word) (hit : (wordRegion base i).Contains p) : (pointRegion base).Contains p :=
  slice_inside _ _ _ valid (by change 8*i.val+8 ≤ 144; have := i.isLt; omega) (by decide) p hit

theorem word_disjoint {base : Word} (valid : (pointRegion base).Valid) (i j : Fin 18) (diff : i ≠ j) :
    (wordRegion base i).Disjoint (wordRegion base j) := by
  have unlike : i.val ≠ j.val := fun same => diff (Fin.ext same)
  have hi := i.isLt
  have hj := j.isLt
  by_cases earlier : i.val < j.val
  · exact slices_disjoint _ _ _ _ _ valid (by omega) (by change 8*j.val+8 ≤ 144; omega)
      (by decide) (by decide)
  · exact fun p hit => slices_disjoint _ (8*j.val) 8 (8*i.val) 8 valid (by omega)
      (by change 8*i.val+8 ≤ 144; omega) (by decide) (by decide) p hit.symm

theorem word_store_same (m : Arm64.Memory) (p w : Word) : (m.write64 p w).read64 p = w := by
  simpa [writeWords] using writeWords_word m p (fun _ => w) 1 0 (by decide) (by decide)

theorem word_store_outside (m : Arm64.Memory) (dst w : Word) {p : Word}
    (valid : (⟨dst, 8⟩ : Region).Valid) (outside : ¬(⟨dst, 8⟩ : Region).Contains p) :
    (m.write64 dst w).cells p = m.cells p :=
  write64_cells_outside m dst p w (caller_outside_delta _ valid p outside)

theorem word_store_preserve (m : Arm64.Memory) (dst src w : Word)
    (dv : (⟨dst, 8⟩ : Region).Valid) (sv : (⟨src, 8⟩ : Region).Valid)
    (apart : (⟨dst, 8⟩ : Region).Disjoint (⟨src, 8⟩ : Region)) :
    (m.write64 dst w).read64 src = m.read64 src := by
  apply read64_eq_of_cells
  intro j
  apply word_store_outside m dst w dv
  intro hit
  exact apart _ ⟨hit, caller_region_contains_offset _ sv j.val j.isLt⟩

def infinityLocations (i : Fin 3) : List (Fin 18) :=
  let k := 2*i.val
  [⟨k, by have := i.isLt; omega⟩, ⟨k+1, by have := i.isLt; omega⟩,
   ⟨k+6, by have := i.isLt; omega⟩, ⟨k+7, by have := i.isLt; omega⟩,
   ⟨k+12, by have := i.isLt; omega⟩, ⟨k+13, by have := i.isLt; omega⟩]

def infinityWord (word : Nat → Word) (i : Fin 18) : Word :=
  if i.val < 12 then word (i.val % 6) else 0#64

def infinityStores (word : Nat → Word) (i : Fin 3) : List (Fin 18 × Word) :=
  (infinityLocations i).map fun j => (j, infinityWord word j)

def storeWords (base : Word) (m : Arm64.Memory) : List (Fin 18 × Word) → Arm64.Memory
  | [] => m
  | (i,x) :: rest => storeWords base (m.write64 (wordRegion base i).base x) rest

theorem stores_outside {base : Word} (valid : (pointRegion base).Valid)
    (m : Arm64.Memory) (writes : List (Fin 18 × Word)) (p : Word) (away : ¬(pointRegion base).Contains p) :
    (storeWords base m writes).cells p = m.cells p := by
  induction writes generalizing m with
  | nil => rfl
  | cons h tail ih =>
    rcases h with ⟨i,x⟩
    exact (ih _).trans (word_store_outside _ _ _ (word_valid valid i)
      (fun entered => away (word_inside valid i p entered)))

theorem last_store {base : Word} (valid : (pointRegion base).Valid)
    (m : Arm64.Memory) (writes : List (Fin 18 × Word)) (i : Fin 18)
    (noChange : ∀ pair ∈ writes, pair.1 ≠ i) :
    (storeWords base m writes).read64 (wordRegion base i).base = m.read64 (wordRegion base i).base := by
  induction writes generalizing m with
  | nil => rfl
  | cons h tail ih =>
    rcases h with ⟨j,x⟩
    exact (ih _ (fun p mem => noChange p (List.mem_cons_of_mem _ mem))).trans
      (word_store_preserve _ _ _ _ (word_valid valid j) (word_valid valid i)
        (word_disjoint valid j i (noChange (j,x) (List.mem_cons_self ..))))

theorem storeWords_append (base : Word) (m : Arm64.Memory) (a b : List (Fin 18 × Word)) :
    storeWords base m (a ++ b) = storeWords base (storeWords base m a) b := by
  induction a generalizing m with
  | nil => rfl
  | cons h tail ih => cases h; exact ih _

theorem read_stores {base : Word} (valid : (pointRegion base).Valid)
    (m : Arm64.Memory) (writes : List (Fin 18 × Word)) (i : Fin 18) (x : Word)
    (once : (writes.map Prod.fst).Nodup) (recorded : (i,x) ∈ writes) :
    (storeWords base m writes).read64 (wordRegion base i).base = x := by
  induction writes generalizing m with
  | nil => cases recorded
  | cons h tail ih =>
    rcases h with ⟨j,y⟩
    simp only [List.map_cons, List.nodup_cons] at once
    rcases List.mem_cons.mp recorded with here | later
    · cases here
      exact (last_store valid _ _ i (fun p member same =>
        once.1 (List.mem_map.mpr ⟨p, member, same⟩))).trans (word_store_same _ _ _)
    · exact ih _ once.2 later

theorem reads_after_stores (m : Arm64.Memory) (base : Word) (writes : List (Fin 18 × Word))
    (p : Word) (n : Nat) (allowed : m.canRead p n = true) :
    (storeWords base m writes).canRead p n = true := by
  induction writes generalizing m with
  | nil => exact allowed
  | cons h tail ih =>
    rcases h with ⟨j,y⟩
    apply ih
    simpa [writeWords] using Crypto.HMACSHA256.ARM64.writeWords_canRead m (wordRegion base j).base
      (fun _ => y) 1 p n allowed

theorem writes_after_stores (m : Arm64.Memory) (base : Word) (writes : List (Fin 18 × Word))
    (p : Word) (n : Nat) : (storeWords base m writes).canWrite p n = m.canWrite p n := by
  induction writes generalizing m with
  | nil => rfl
  | cons h tail ih =>
    rcases h with ⟨j,y⟩
    change (storeWords base (m.write64 (wordRegion base j).base y) tail).canWrite p n = _
    rw [ih]
    simpa [writeWords] using Crypto.HMACSHA256.ARM64.writeWords_canWrite m (wordRegion base j).base
      (fun _ => y) 1 p n

def fillPlan (word : Nat → Word) : Nat → List (Fin 18 × Word)
  | 0 => []
  | k+1 => fillPlan word k ++ if fit : k < 3 then infinityStores word ⟨k,fit⟩ else []

theorem fill_unique (word : Nat → Word) : ((fillPlan word 3).map Prod.fst).Nodup := by
  change ([0,1,6,7,12,13,2,3,8,9,14,15,4,5,10,11,16,17] : List (Fin 18)).Nodup
  decide +kernel

theorem fill_member (word : Nat → Word) (j : Fin 18) :
    (j, infinityWord word j) ∈ fillPlan word 3 := by
  have index : j ∈ ((fillPlan word 3).map Prod.fst) := by
    change j ∈ ([0,1,6,7,12,13,2,3,8,9,14,15,4,5,10,11,16,17] : List (Fin 18))
    fin_cases j <;> decide +kernel
  obtain ⟨p, h, same⟩ := List.mem_map.mp index
  have spec : ∀ pair ∈ fillPlan word 3, pair.2 = infinityWord word pair.1 := by
    intro pair member
    simp only [fillPlan, dif_pos (by decide : 0 < 3), dif_pos (by decide : 1 < 3),
      dif_pos (by decide : 2 < 3), List.nil_append, List.mem_append, infinityStores, List.mem_map] at member
    rcases member with (⟨j, _, rfl⟩ | ⟨j, _, rfl⟩) | ⟨j, _, rfl⟩ <;> rfl
  have snd := spec p h
  rcases p with ⟨k,w⟩
  change k = j at same
  subst k
  change w = infinityWord word j at snd
  subst w
  exact h

end Crypto.BlsG1Add.ARM64
