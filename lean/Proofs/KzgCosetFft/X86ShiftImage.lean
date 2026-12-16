import Proofs.KzgCosetFft.X86ShiftLayout
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.CosetFft.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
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
open Crypto.Poly1305.X86_64 (loaded CodeAuthority)
open Crypto.Kzg.FrMul.X86_64 (correctionConstants constantWord)

def shiftProduct (base : Val) := ShiftVals.X86_64.multiplyBase (shiftBase base)
def shiftPool (base : Val) := FrMul.X86_64.poolRegion (shiftProduct base)
def shiftOne (base : Val) := ShiftVals.X86_64.literalArea (shiftBase base)

theorem shift_pool {profile : Profile} {base : Val} {s : Cpu} : shiftPool base ∈ fixedRegions profile base s :=
  shift_listed (by simp [shiftRegions,shiftPool,shiftProduct])
theorem shift_one {profile : Profile} {base : Val} {s : Cpu} : shiftOne base ∈ fixedRegions profile base s :=
  shift_listed (by simp [shiftRegions,shiftOne])

structure ShiftImage {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) : Prop where
  poolAlign : (shiftPool base).base.toNat % 8 = 0
  oneAlign : (shiftOne base).base.toNat % 8 = 0
  one : readLimbs (byteView s.mem) (shiftOne base).base = oneWords
  modulusMatch : FrMul.pack (correctionConstants s (shiftProduct base)) = modulus
  inverse : constantWord s (shiftProduct base) 32 = BitVec.ofNat 64 negInverse
  code : loaded ShiftVals.x86Instructions (shiftBase base) s
  codeRights : CodeAuthority ShiftVals.x86Instructions (shiftBase base) c.authority
  product : FrMul.X86_64.loaded (shiftProduct base) s
  productRights : CodeAuthority FrMul.x86Instructions (shiftProduct base) c.authority

variable {profile : Profile} {base : Val} {s u : Cpu} (c : Invocation profile base s) (h : ShiftEntry profile base s u)
variable (im : ShiftImage c)
include c h

theorem ShiftEntry.room : 168 ≤ (u.regs.get .rsp).toNat := by
  have := c.stackSpace
  rw [h.stack]
  unfold childStack
  rw [BitVec.toNat_sub_of_le (by change 64 ≤ (s.regs.get .rsp).toNat;omega)]
  change 168 ≤ (s.regs.get .rsp).toNat - 64
  omega

theorem ShiftEntry.align : (u.regs.get .rsp).toNat % 16 = 8 := by
  have a := c.stackSpace
  have b := c.align
  rw [h.stack]
  unfold childStack
  rw [BitVec.toNat_sub_of_le (by change 64 ≤ (s.regs.get .rsp).toNat;omega)]
  change ((s.regs.get .rsp).toNat - 64) % 16 = 8
  omega

include im in
theorem ShiftEntry.one : readLimbs (byteView u.mem) (shiftOne base).base = oneWords := by
  rw [h.block c shift_one (by change 32 ≤ 32;decide)]
  exact im.one

theorem ShiftEntry.constant_word (i : Nat) (hi : i+8 ≤ 40) :
    constantWord u (shiftProduct base) i = constantWord s (shiftProduct base) i := by
  rw [constantWord,constantWord,byteView_read64,byteView_read64,BitVec.ofNat_add,← BitVec.add_assoc]
  exact h.word c shift_pool i hi

include im
theorem ShiftEntry.correction :
    FrMul.pack (correctionConstants u (shiftProduct base)) = modulus := by
  unfold correctionConstants
  rw [h.constant_word c 0 (by decide),h.constant_word c 8 (by decide),
    h.constant_word c 16 (by decide),h.constant_word c 24 (by decide)]
  exact im.modulusMatch

theorem ShiftEntry.loaded : loaded ShiftVals.x86Instructions (shiftBase base) u := by
  have l : ShiftVals.X86_64.codeArea (shiftBase base) ∈ fixedRegions profile base s :=
    shift_listed (by simp [shiftRegions])
  intro i hi
  exact (congrArg UInt8.ofBitVec (h.fixed _ l _ (caller_region_contains_offset _ (c.fixedValid _ l) i hi))).trans
    (im.code i hi)

theorem ShiftEntry.multiply : FrMul.X86_64.loaded (shiftProduct base) u := by
  have l : FrMul.X86_64.codeRegion (shiftProduct base) ∈ fixedRegions profile base s :=
    shift_listed (by simp [shiftRegions,shiftProduct])
  intro i hi
  exact (congrArg UInt8.ofBitVec (h.fixed _ l _ (caller_region_contains_offset _ (c.fixedValid _ l) i hi))).trans
    (im.product i hi)

end Crypto.Kzg.CosetFft.X86_64
