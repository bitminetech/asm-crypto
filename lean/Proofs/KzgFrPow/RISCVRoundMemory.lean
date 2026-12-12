import Proofs.KzgFrPow.RISCVRoundProduct
import Proofs.HMACSHA256.RegionSlice

namespace Crypto.Kzg.FrPow.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.ARM64.Imported (caller_region_read caller_region_write)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.Kzg.FrMul (negInverse)
open Crypto.Kzg.FrSub (modulus modulusWords)
open Crypto.Kzg.FrMul.RISCV64 (Inputs Footprints CallGrants leftRegion rightRegion resultRegion stackRegion
  savedStack constantRegion poolAddress read_outside_stack load_limbs_outside)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Poly1305.RISCV64 (CodeGrants)

def roundStack (s : CPU) : Region := ⟨s.reg 2#5 - 80#64, 176⟩
def accumulatorArea (s : CPU) : Region := regionSlice (roundStack s) 80 32
def temporaryArea (s : CPU) : Region := regionSlice (roundStack s) 144 32
def leftArea (site : ProductSite) (s : CPU) : Region :=
  match site with
  | .square => accumulatorArea s
  | .multiply => temporaryArea s
def outputArea (site : ProductSite) (s : CPU) : Region :=
  match site with
  | .square => temporaryArea s
  | .multiply => accumulatorArea s
def innerStack (s : CPU) : Region := regionSlice (roundStack s) 0 80
def rightArea (site : ProductSite) (s : CPU) : Region :=
  match site with
  | .square => accumulatorArea s
  | .multiply => copyArea s
def modulusArea (base : Addr) : Region :=
  ⟨Routine.multiply.address base + BitVec.ofNat 64 Crypto.Kzg.FrMul.riscvModulusOffset, 40⟩

theorem accumulator_base (s : CPU) : (accumulatorArea s).base = s.reg 2#5 := by
  change s.reg 2#5 - 80#64 + 80#64 = _
  exact BitVec.sub_add_cancel _ _

theorem copy_area_slice (s : CPU) : copyArea s = regionSlice (roundStack s) 112 32 := by
  unfold copyArea copyAddress regionSlice roundStack
  congr 1
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

structure RoundMemory (base : Addr) (s : CPU) : Prop where
  frame : (roundStack s).Valid
  aligned : (s.reg 2#5).toNat % 8 = 0
  stackRead : ∀ p, (roundStack s).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (roundStack s).Contains p → s.mem.canWrite p 1 = true
  pool : (modulusArea base).Valid
  poolAligned : (modulusArea base).base.toNat % 8 = 0
  poolSeparate : (roundStack s).Disjoint (modulusArea base)
  poolRead : ∀ p, (modulusArea base).Contains p → s.mem.canRead p 1 = true
  modulusMatches : readLimbs s.mem (modulusArea base).base = modulusWords
  inverseMatches : s.mem.read64 ((modulusArea base).base + 32#64) = BitVec.ofNat 64 negInverse
  canonicalAcc : (readLimbs s.mem (accumulator s)).value < modulus
  canonicalCopy : (readLimbs s.mem (copyAddress s)).value < modulus

structure ProductAreas (site : ProductSite) (base : Addr) (s : CPU) : Prop where
  left : leftRegion (site.entered s) = leftArea site s
  right : rightRegion (site.entered s) = rightArea site s
  output : resultRegion (site.entered s) = outputArea site s
  scratch : stackRegion (site.entered s) = innerStack s
  constants : constantRegion (site.entered s) = modulusArea base

theorem ProductSite.areas (site : ProductSite) {base : Addr} {s : CPU}
    (pc : s.pc = base + BitVec.ofNat 64 site.prepareOffset) : ProductAreas site base s := by
  obtain ⟨left, right, dst, target, _, _, stack⟩ := site.entry s base pc
  have tmp : (temporaryArea s).base = s.reg 2#5 + 64#64 := by
    change s.reg 2#5 - 80#64 + 144#64 = _
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold leftRegion
    rw [show (site.entered s).reg 10 = _ from left]
    cases site
    · change (⟨s.reg 2#5 + 0#64, 32⟩ : Region) = accumulatorArea s
      rw [BitVec.add_zero, ← accumulator_base s]; rfl
    · change (⟨s.reg 2#5 + 64#64, 32⟩ : Region) = temporaryArea s
      rw [← tmp]; rfl
  · unfold rightRegion
    rw [show (site.entered s).reg 11 = _ from right]
    cases site
    · change (⟨s.reg 2#5 + 0#64, 32⟩ : Region) = accumulatorArea s
      rw [BitVec.add_zero, ← accumulator_base s]; rfl
    · rfl
  · unfold resultRegion
    rw [show (site.entered s).reg 12 = _ from dst]
    cases site
    · change (⟨s.reg 2#5 + 64#64, 32⟩ : Region) = temporaryArea s
      rw [← tmp]; rfl
    · change (⟨s.reg 2#5 + 0#64, 32⟩ : Region) = accumulatorArea s
      rw [BitVec.add_zero, ← accumulator_base s]; rfl
  · unfold stackRegion savedStack innerStack regionSlice roundStack
    rw [show (site.entered s).reg 2 = _ from stack, BitVec.add_zero]
  · unfold constantRegion poolAddress modulusArea
    rw [target]
    rfl

theorem RoundMemory.footprints {base : Addr} {s : CPU} (m : RoundMemory base s)
    (site : ProductSite) (places : ProductAreas site base s) : Footprints (site.entered s) := by
  have stack : (innerStack s).Valid := regionSlice_valid _ _ _ m.frame (by change 80 ≤ 176; decide)
  have acc : (accumulatorArea s).Valid := regionSlice_valid _ _ _ m.frame (by change 112 ≤ 176; decide)
  have temp : (temporaryArea s).Valid := regionSlice_valid _ _ _ m.frame (by change 176 ≤ 176; decide)
  have copy : (copyArea s).Valid := by
    rw [copy_area_slice]
    exact regionSlice_valid _ _ _ m.frame (by change 144 ≤ 176; decide)
  have disjoint : (innerStack s).Disjoint (accumulatorArea s) :=
    regionSlices_disjoint _ _ _ _ _ m.frame (by decide) (by change 112 ≤ 176; decide)
  have disjointCopy : (innerStack s).Disjoint (copyArea s) := by
    rw [copy_area_slice]
    exact regionSlices_disjoint _ _ _ _ _ m.frame (by decide) (by change 144 ≤ 176; decide)
  have disjointTemp : (innerStack s).Disjoint (temporaryArea s) :=
    regionSlices_disjoint _ _ _ _ _ m.frame (by decide) (by change 176 ≤ 176; decide)
  refine ⟨places.scratch.symm ▸ stack, ?_, ?_, ?_, places.constants.symm ▸ m.pool, ?_, ?_, ?_, ?_⟩
  · rw [places.output]; cases site <;> assumption
  · rw [places.left]; cases site <;> assumption
  · rw [places.right]; cases site <;> assumption
  · rw [places.scratch, places.output]; cases site <;> assumption
  · rw [places.scratch, places.left]; cases site <;> assumption
  · rw [places.scratch, places.right]; cases site <;> assumption
  · rw [places.scratch, places.constants]
    exact fun p outside => m.poolSeparate p ⟨regionSlice_inside _ _ _ m.frame (by change 80 ≤ 176; decide) p outside.1, outside.2⟩

theorem RoundMemory.product_inputs {base : Addr} {s : CPU} (m : RoundMemory base s)
    (site : ProductSite) (places : ProductAreas site base s) : Inputs (site.entered s) := by
  let u := site.entered s
  have areas := m.footprints site places
  have memory : u.mem = s.mem :=
    (site.entry s (s.pc - BitVec.ofNat 64 site.prepareOffset) (by rw [BitVec.sub_add_cancel])).2.2.2.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · change readLimbs (Crypto.Kzg.FrMul.RISCV64.savedMemory u) (constantRegion u).base = _
    rw [load_limbs_outside u areas.stack _ areas.constants areas.constantsSeparate (by change 32 ≤ 40; decide),
      places.constants, memory]
    exact m.modulusMatches
  · change (Crypto.Kzg.FrMul.RISCV64.savedMemory u).read64 ((constantRegion u).base + BitVec.ofNat 64 32) = _
    rw [read_outside_stack u areas.stack _ areas.constants areas.constantsSeparate 32 (by change 40 ≤ 40; decide),
      places.constants, memory]
    exact m.inverseMatches
  · change (readLimbs (Crypto.Kzg.FrMul.RISCV64.savedMemory u) (rightRegion u).base).value < _
    rw [load_limbs_outside u areas.stack _ areas.right areas.rightSeparate (by change 32 ≤ 32; decide), places.right, memory]
    cases site
    · change (readLimbs s.mem (accumulatorArea s).base).value < _
      rw [accumulator_base]
      exact m.canonicalAcc
    · exact m.canonicalCopy

end Crypto.Kzg.FrPow.RISCV64
