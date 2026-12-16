import Proofs.KzgCosetFft.ARMShiftLayout
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.CosetFft.ARM64
open Arm64 (State)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.Fft (Request Layout)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrMul (negInverse)
open Crypto.Kzg.FrSub (modulusWords modulus)
open Crypto.Kzg.FrInverse (oneWords)

def shiftProduct (base : Word) := ShiftVals.ARM64.multiplyBase (shiftBase base)
def shiftPool (base : Word) := FrMul.ARM64.modulusRegion (shiftProduct base)
def shiftOne (base : Word) := ShiftVals.ARM64.literalArea (shiftBase base)

theorem shift_pool {base : Word} {s : State} : shiftPool base ∈ fixedRegions base s :=
  shift_listed (by simp [shiftRegions,shiftPool,shiftProduct,ShiftVals.ARM64.fixedRegions])
theorem shift_one {base : Word} {s : State} : shiftOne base ∈ fixedRegions base s :=
  shift_listed (by simp [shiftRegions,shiftOne,ShiftVals.ARM64.fixedRegions])

structure ShiftImage (base : Word) (s : State) : Prop where
  poolAlign : (shiftPool base).base.toNat % 8 = 0
  oneAlign : (shiftOne base).base.toNat % 8 = 0
  one : readLimbs s.mem (shiftOne base).base = oneWords
  modulusMatch : readLimbs s.mem (shiftPool base).base = modulusWords
  inverse : s.mem.read64 ((shiftPool base).base + 32#64) = BitVec.ofNat 64 negInverse

variable {base : Word} {s u : State} (c : Invocation base s) (h : ShiftEntry base s u)
variable (im : ShiftImage base s)
include c h

theorem ShiftEntry.room : 160 ≤ (u.sp).toNat := by
  have := c.enoughStack
  rw [h.stack]
  unfold localStack
  rw [BitVec.toNat_sub_of_le (by change 96 ≤ (s.sp).toNat;omega)]
  change 160 ≤ (s.sp).toNat - 96
  omega

theorem ShiftEntry.align : (u.sp).toNat % 16 = 0 := by
  have a := c.enoughStack
  have b := c.stackAlign
  rw [h.stack]
  unfold localStack
  rw [BitVec.toNat_sub_of_le (by change 96 ≤ (s.sp).toNat;omega)]
  change ((s.sp).toNat - 96) % 16 = 0
  omega

include im in
theorem ShiftEntry.one : readLimbs u.mem (shiftOne base).base = oneWords := by
  rw [h.block c shift_one (by change 32 ≤ 32;decide)]
  exact im.one

open Crypto.ARM64.Imported (codeLoaded_of_cells)
theorem ShiftEntry.loaded (tag : ShiftVals.ARM64.Image) :
    (ShiftVals.ARM64.imageAt (shiftBase base) tag).CodeLoaded u.mem := by
  apply codeLoaded_of_cells (c.code (.shift tag))
  intro i hi
  cases tag with
  | shift =>
    have l : (⟨shiftBase base,192⟩ : Region) ∈ fixedRegions base s :=
      shift_listed (by simp [shiftRegions,ShiftVals.ARM64.fixedRegions])
    exact h.fixed _ l _ (caller_region_contains_offset _ (c.fixedValid _ l) i hi)
  | multiply =>
    have l : FrMul.ARM64.programRegion (shiftProduct base) ∈ fixedRegions base s :=
      shift_listed (by simp [shiftRegions,ShiftVals.ARM64.fixedRegions,shiftProduct])
    exact h.fixed _ l _ (caller_region_contains_offset _ (c.fixedValid _ l) i hi)

include im
theorem ShiftEntry.correction : readLimbs u.mem (shiftPool base).base = modulusWords := by
  rw [h.block c shift_pool (by change 32 ≤ 40;decide)]
  exact im.modulusMatch

theorem ShiftEntry.inverse :
    u.mem.read64 ((shiftPool base).base + 32#64) = BitVec.ofNat 64 negInverse :=
  (h.word c shift_pool 32 (by change 32+8 ≤ 40;decide)).trans im.inverse

end Crypto.Kzg.CosetFft.ARM64
