import Proofs.KzgCosetFft.RISCVShiftLayout
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.CosetFft.RISCV64
open Crypto.RISCV64 (CPU Addr)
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
open Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (canExec_cells_eq read8_of_cell)
open Crypto.Kzg.ShiftVals.RISCV64 (Image imageArea)

def shiftProduct (base : Addr) := ShiftVals.RISCV64.multiplyBase (shiftBase base)
def shiftPool (base : Addr) := ShiftVals.RISCV64.poolArea (shiftBase base)
def shiftOne (base : Addr) := ShiftVals.RISCV64.oneArea (shiftBase base)

theorem shift_pool {base : Addr} {s : CPU} : shiftPool base ∈ constants base s :=
  shift_listed (by simp [shiftRegions,shiftPool,shiftProduct])
theorem shift_one {base : Addr} {s : CPU} : shiftOne base ∈ constants base s :=
  shift_listed (by simp [shiftRegions,shiftOne])

structure ShiftImage (base : Addr) (s : CPU) : Prop where
  poolAlign : (shiftPool base).base.toNat % 8 = 0
  oneAlign : (shiftOne base).base.toNat % 8 = 0
  one : readLimbs s.mem (shiftOne base).base = oneWords
  modulusMatch : readLimbs s.mem (shiftPool base).base = modulusWords
  inverse : s.mem.read64 ((shiftPool base).base + 32#64) = BitVec.ofNat 64 negInverse
  valid : ∀ i : Image, (imageArea (shiftBase base) i).Valid
  aligned : ∀ i : Image, (i.address (shiftBase base)).toNat % 2 = 0
  loaded : ∀ i : Image, Crypto.Poly1305.RISCV64.loaded i.bytes (i.address (shiftBase base)) s
  place : ∀ i : Image, ChunkCodePlacement i.bytes (i.address (shiftBase base)) s.mem

variable {base : Addr} {s u : CPU} (c : Invocation base s) (h : ShiftEntry base s u)
variable (im : ShiftImage base s)
include c h

theorem ShiftEntry.room : 256 ≤ (u.reg 2#5).toNat := by
  have := c.enoughStack
  rw [h.stack]

  rw [BitVec.toNat_sub_of_le (by change 112 ≤ (s.reg 2#5).toNat;omega)]
  change 256 ≤ (s.reg 2#5).toNat - 112
  omega

theorem ShiftEntry.align : (u.reg 2#5).toNat % 16 = 0 := by
  have a := c.enoughStack
  have b := c.stackAlign
  rw [h.stack]

  rw [BitVec.toNat_sub_of_le (by change 112 ≤ (s.reg 2#5).toNat;omega)]
  change ((s.reg 2#5).toNat - 112) % 16 = 0
  omega

include im in
theorem ShiftEntry.one : readLimbs u.mem (shiftOne base).base = oneWords := by
  rw [h.block c shift_one (by change 32 ≤ 32;decide)]
  exact im.one

include im
theorem ShiftEntry.correction : readLimbs u.mem (shiftPool base).base = modulusWords := by
  rw [h.block c shift_pool (by change 32 ≤ 40;decide)]
  exact im.modulusMatch

theorem ShiftEntry.inverse :
    u.mem.read64 ((shiftPool base).base + 32#64) = BitVec.ofNat 64 negInverse :=
  (h.word c shift_pool 32 (by change 32+8 ≤ 40;decide)).trans im.inverse

theorem ShiftEntry.code_cell (i : Image) (j : Nat) (fit : j < byteLength i.bytes + 2) :
    u.mem.cells (i.address (shiftBase base) + BitVec.ofNat 64 j) =
      s.mem.cells (i.address (shiftBase base) + BitVec.ofNat 64 j) :=
  h.fixed _ (.inr (.inr (.inl ⟨i,caller_region_contains_offset _ (im.valid i) j fit⟩)))

theorem ShiftEntry.placement (i : Image) :
    ChunkCodePlacement i.bytes (i.address (shiftBase base)) u.mem :=
  ⟨(im.place i).window,(canExec_cells_eq _ _ _ _ (h.code_cell c im i)).trans (im.place i).executable,
    (im.place i).packed⟩

theorem ShiftEntry.loaded (i : Image) :
    Crypto.Poly1305.RISCV64.loaded i.bytes (i.address (shiftBase base)) u := by
  intro j fit
  exact (congrArg UInt8.ofBitVec (read8_of_cell _ (h.code_cell c im i j (by omega)))).trans (im.loaded i j fit)

end Crypto.Kzg.CosetFft.RISCV64
