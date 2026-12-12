import Proofs.Ed25519Hash.RISCV64UpdateAdmission

namespace Crypto.Ed25519.Hash.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (savedBase caller_enter_saved)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint regionSlice_valid)
open Crypto.HMACSHA256.ARM64 (writeWords_outside read64_eq_of_cells)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)

def outerSaves (s : CPU) : Region := regionSlice (fullFrame s) 1168 104

theorem outerSaves_base (s : CPU) : (outerSaves s).base = savedBase s := by
  change s.reg 2#5 - 1280#64 + 1168#64 = s.reg 2#5 - 112#64
  bv_omega

theorem outerSaves_inside (s : CPU) (valid : (fullFrame s).Valid) (p : Addr)
    (hit : (outerSaves s).Contains p) : (fullFrame s).Contains p :=
  regionSlice_inside _ 1168 104 valid (by change 1168 + 104 ≤ 1280; decide) p hit

def OuterSaved (original current : CPU) : Prop :=
  ∀ p, (outerSaves original).Contains p → current.mem.cells p = (entered original).mem.cells p

theorem copied_saved {base : Addr} {s : CPU} {words : Nat}
    (valid : (fullFrame s).Valid) (openShape : OpenedView s base words)
    (place : PrefixPlacement (opened s) words) :
    OuterSaved s (copied s words) := by
  have header : descriptorAddress s = (regionSlice (fullFrame s) 1072 24).base := by
    rw [descriptorAddress, frameBase_eq, regionSlice, BitVec.add_assoc]
    rfl
  have payload : descriptorAddress s + 24#64 = (regionSlice (fullFrame s) 1096 (8 * words)).base := by
    rw [descriptorAddress, frameBase_eq, regionSlice]
    simp only [BitVec.add_assoc]
    rfl
  have size : 1096 + 8 * words ≤ 1168 := by rcases place.length with rfl | rfl <;> decide
  have copyValid := regionSlice_valid (fullFrame s) 1096 (8 * words) valid
    (by change 1096 + 8 * words ≤ 1280; omega)
  have headerValid := regionSlice_valid (fullFrame s) 1072 24 valid (by change 1072 + 24 ≤ 1280; decide)
  intro p hit
  have awayHeader : ¬(regionSlice (fullFrame s) 1072 24).Contains p :=
    fun h => regionSlices_disjoint _ 1072 24 1168 104 valid (by decide)
      (by change 1168 + 104 ≤ 1280; decide) p ⟨h, hit⟩
  have awayCopy : ¬(regionSlice (fullFrame s) 1096 (8 * words)).Contains p :=
    fun h => regionSlices_disjoint _ 1096 (8 * words) 1168 104 valid size
      (by change 1168 + 104 ≤ 1280; decide) p ⟨h, hit⟩
  have unchanged : (copied s words).mem.cells p = (opened s).mem.cells p := by
    rw [copiedMemory openShape place]
    apply writeWords_outside
    rw [payload]
    exact caller_outside_delta _ copyValid p awayCopy
  refine unchanged.trans ?_
  rw [headerMemory openShape]
  apply writeWords_outside
  rw [header]
  exact caller_outside_delta _ headerValid p awayHeader

theorem initial_saved {base : Addr} {s : CPU} {words : Nat} (valid : (fullFrame s).Valid)
    (init : InitView s base words) (head : OpenedView s base words)
    (place : PrefixPlacement (opened s) words) :
    OuterSaved s (initialized s words) := by
  intro p hit
  refine (init.beforeInit p ?_).trans (copied_saved valid head place p hit)
  intro wrote
  have shape : (Region.mk (frameBase s) 72) = regionSlice (fullFrame s) 864 72 := by
    rw [regionSlice, frameBase_eq]
  rw [shape] at wrote
  exact regionSlices_disjoint _ 864 72 1168 104 valid (by decide)
    (by change 1168 + 104 ≤ 1280; decide) p ⟨wrote, hit⟩

theorem outer_saved_word {s out : CPU} (valid : (fullFrame s).Valid) (saved : OuterSaved s out) (i : Fin 13) :
    out.mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) = s.reg (frameSlot i.val).register := by
  refine Eq.trans ?_ (caller_enter_saved s 304 i)
  apply read64_eq_of_cells
  intro j
  apply saved
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← outerSaves_base]
  exact caller_region_contains_offset (outerSaves s)
    (regionSlice_valid _ 1168 104 valid (by change 1168 + 104 ≤ 1280; decide)) _
    (by change 8 * i.val + j.val < 104; have := i.isLt; have := j.isLt; omega)

end Crypto.Ed25519.Hash.RISCV64
