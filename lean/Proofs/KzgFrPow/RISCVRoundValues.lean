import Proofs.KzgFrPow.RISCVRoundResources
import Proofs.KzgFrPow.RISCVSelect

namespace Crypto.Kzg.FrPow.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.Kzg.FrMul.RISCV64 (stackRegion resultRegion)
open Crypto.Kzg.FrInverse (encodeValue encoded_canonical)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open EthLib.Cryptography.Bls (Fr)

theorem temporary_base (s : CPU) : (temporaryArea s).base = s.reg 2#5 + 64#64 := by
  change s.reg 2#5 - 80#64 + 144#64 = _
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem limb_frame {s t : CPU} (r : Region) (valid : r.Valid) (fit : 32 ≤ r.bytes)
    (cells : ∀ p, r.Contains p → t.mem.cells p = s.mem.cells p) :
    readLimbs t.mem r.base = readLimbs s.mem r.base := by
  have word (off : Nat) (fits : off + 8 ≤ r.bytes) :
      t.mem.read64 (r.base + BitVec.ofNat 64 off) = s.mem.read64 (r.base + BitVec.ofNat 64 off) := by
    apply read64_eq_of_cells
    intro i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact cells _ (caller_region_contains_offset r valid _ (by have := i.isLt; omega))
  have low : t.mem.read64 r.base = s.mem.read64 r.base := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using word 0 (by omega)
  simp only [readLimbs, low, word 8 (by omega), word 16 (by omega), word 24 (by omega)]

theorem RoundProductResult.keeps_base {site : ProductSite} {base : Addr} {s t : CPU} {a b : Fr}
    (ran : RoundProductResult site base s t a b) (pc : s.pc = base + BitVec.ofNat 64 site.prepareOffset)
    (known : (roundStack s).Valid) :
    readLimbs t.mem (copyAddress t) = readLimbs s.mem (copyAddress s) := by
  have areas := site.areas pc
  have fit : (copyArea s).Valid := by
    rw [copy_area_slice]
    exact regionSlice_valid _ _ _ known (by change 144 ≤ 176; decide)
  have child : (innerStack s).Disjoint (copyArea s) := by
    rw [copy_area_slice]
    exact regionSlices_disjoint _ 0 80 112 32 known (by decide) (by change 144 ≤ 176; decide)
  have output : (outputArea site s).Disjoint (copyArea s) := by
    rw [copy_area_slice]
    cases site
    · exact fun p h => regionSlices_disjoint _ 112 32 144 32 known (by decide) (by change 176 ≤ 176; decide) p h.symm
    · exact regionSlices_disjoint _ 80 32 112 32 known (by decide) (by change 144 ≤ 176; decide)
  rw [show copyAddress t = copyAddress s from congrArg (· + 32#64) ran.registers.stack]
  apply limb_frame (copyArea s) fit (by change 32 ≤ 32; decide)
  intro p inside
  exact ran.frame p (areas.scratch ▸ fun h => child p ⟨h, inside⟩)
    (areas.output ▸ fun h => output p ⟨h, inside⟩)

theorem RoundProductResult.square_keeps_acc {base : Addr} {s t : CPU} {a b : Fr}
    (ran : RoundProductResult .square base s t a b) (pc : s.pc = base + 0x80#64)
    (known : (roundStack s).Valid) :
    readLimbs t.mem (accumulator t) = readLimbs s.mem (accumulator s) := by
  have places := ProductSite.square.areas pc
  have fit : (accumulatorArea s).Valid := regionSlice_valid _ 80 32 known (by change 112 ≤ 176; decide)
  have child : (innerStack s).Disjoint (accumulatorArea s) :=
    regionSlices_disjoint _ 0 80 80 32 known (by decide) (by change 112 ≤ 176; decide)
  have output : (temporaryArea s).Disjoint (accumulatorArea s) :=
    fun p h => regionSlices_disjoint _ 80 32 144 32 known (by decide) (by change 176 ≤ 176; decide) p h.symm
  rw [show accumulator t = accumulator s from ran.registers.stack, show accumulator s = _ from (accumulator_base s).symm]
  apply limb_frame (accumulatorArea s) fit (by change 32 ≤ 32; decide)
  intro p inside
  apply ran.frame
  · rw [places.scratch]; exact fun h => child p ⟨h, inside⟩
  · rw [places.output]; exact fun h => output p ⟨h, inside⟩

theorem select_square_values (s : CPU) (valid : (roundStack s).Valid) :
    readLimbs (squareSelected s).mem (accumulator (squareSelected s)) = readLimbs s.mem (s.reg 2#5 + 64#64) ∧
    readLimbs (squareSelected s).mem (copyAddress (squareSelected s)) = readLimbs s.mem (copyAddress s) ∧
    (∀ p, ¬(roundStack s).Contains p → (squareSelected s).mem.cells p = s.mem.cells p) := by
  have acc : (accumulatorArea s).Valid := regionSlice_valid _ 80 32 valid (by change 112 ≤ 176; decide)
  have tmp : (temporaryArea s).Valid := regionSlice_valid _ 144 32 valid (by change 176 ≤ 176; decide)
  have copy : (copyArea s).Valid := by
    rw [copy_area_slice]
    exact regionSlice_valid _ _ _ valid (by change 144 ≤ 176; decide)
  have tempApart : (temporaryArea s).Disjoint (accumulatorArea s) :=
    fun p h => regionSlices_disjoint _ 80 32 144 32 valid (by decide) (by change 176 ≤ 176; decide) p h.symm
  have copyApart : (accumulatorArea s).Disjoint (copyArea s) := by
    rw [copy_area_slice]
    exact regionSlices_disjoint _ 80 32 112 32 valid (by decide) (by change 144 ≤ 176; decide)
  have a : Crypto.BlsG1Neg.copyRegion (s.reg 2#5) 4 = accumulatorArea s := by
    rw [show s.reg 2#5 = _ from (accumulator_base s).symm]; rfl
  have b : Crypto.BlsG1Neg.copyRegion (s.reg 2#5 + 64#64) 4 = temporaryArea s := by
    rw [← temporary_base s]; rfl
  have mem := square_selection_memory s (b.symm ▸ tmp) (a.symm ▸ acc) (a.symm ▸ b.symm ▸ tempApart)
  have sp := square_selection_keeps s 2#5 (by decide) (by decide) (by decide) (by decide)
  have outside (p : Addr) (away : ¬(accumulatorArea s).Contains p) :
      (squareSelected s).mem.cells p = s.mem.cells p := by
    rw [mem]
    apply writeWords_outside
    have offset := caller_outside_delta (accumulatorArea s) acc p away
    simpa only [accumulator_base] using offset
  refine ⟨?_, ?_, ?_⟩
  · have word (i : Fin 4) :
        (squareSelected s).mem.read64 (s.reg 2#5 + BitVec.ofNat 64 (8 * i.val)) =
        s.mem.read64 (s.reg 2#5 + 64#64 + BitVec.ofNat 64 (8 * i.val)) := by
      rw [mem]
      exact writeWords_word _ _ _ _ _ i.isLt (by decide)
    change readLimbs (squareSelected s).mem ((squareSelected s).reg 2#5) = _
    rw [sp]
    have low := word 0
    simp only [show BitVec.ofNat 64 (8 * (0 : Fin 4).val) = 0#64 from rfl, BitVec.add_zero] at low
    have midLow : (squareSelected s).mem.read64 (s.reg 2#5 + 8#64) = s.mem.read64 (s.reg 2#5 + 64#64 + 8#64) := word 1
    have midHigh : (squareSelected s).mem.read64 (s.reg 2#5 + 16#64) = s.mem.read64 (s.reg 2#5 + 64#64 + 16#64) := word 2
    have high : (squareSelected s).mem.read64 (s.reg 2#5 + 24#64) = s.mem.read64 (s.reg 2#5 + 64#64 + 24#64) := word 3
    simp only [readLimbs, low, midLow, midHigh, high]
  · rw [show copyAddress (squareSelected s) = copyAddress s from congrArg (· + 32#64) sp]
    exact limb_frame (copyArea s) copy (by change 32 ≤ 32; decide) (fun p present => outside p (fun h => copyApart p ⟨h, present⟩))
  · intro p absent
    exact outside p (fun h => absent (output_inside .multiply valid p h))

end Crypto.Kzg.FrPow.RISCV64
