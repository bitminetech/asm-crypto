import Proofs.KzgExtendedCells.X86Encoder
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ExtendedCells.X86_64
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

open Crypto.Kzg.FrPow.RISCV64 (block_read_same)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrMul (negInverse)
open Crypto.Kzg.FrSub (modulus modulusWords)

open Crypto.Kzg.FrMul.X86_64 (constantWord correctionConstants)
def encodeProduct (base : Val) := FrCanonical.X86_64.multiplyBase (FrToBytes.X86_64.canonicalBase (encodeBase base))
abbrev encodePool (base : Val) := FrToBytes.X86_64.constantsRegion (encodeBase base)

structure EncoderImage (base : Val) (s : Cpu) : Prop where
  poolAlign : (encodePool base).base.toNat % 8 = 0
  modulusMatch : FrMul.pack (correctionConstants s (encodeProduct base)) = modulus
  inverse : constantWord s (encodeProduct base) 32 = BitVec.ofNat 64 negInverse

variable {profile : Profile} {base : Val} {s u : Cpu} {i : Nat} (c : Invocation profile base s)
    (h : EncoderEntry profile base s u i) (im : EncoderImage base s)
include c h

theorem EncoderEntry.room : 232 ≤ (u.regs.get .rsp).toNat := by
  have := c.stackSpace
  rw [h.stack]
  unfold childStack
  rw [BitVec.toNat_sub_of_le (by change 64 ≤ (s.regs.get .rsp).toNat;omega)]
  change 232 ≤ (s.regs.get .rsp).toNat - 64
  omega

theorem EncoderEntry.align : (u.regs.get .rsp).toNat % 16 = 8 := by
  have a := c.stackSpace
  have b := c.align
  rw [h.stack]
  unfold childStack
  rw [BitVec.toNat_sub_of_le (by change 64 ≤ (s.regs.get .rsp).toNat;omega)]
  change ((s.regs.get .rsp).toNat - 64) % 16 = 8
  omega



theorem EncoderEntry.word {r : Region} (l : r ∈ fixedRegions profile base s) (j : Nat) (width : j + 8 ≤ r.bytes) :
    (byteView u.mem).read64 (r.base + BitVec.ofNat 64 j) = (byteView s.mem).read64 (r.base + BitVec.ofNat 64 j) :=
  BatchInverse.load_same _ (c.fixedValid _ l) _ width (fun p hit => FrPow.X86_64.same_cell_of_read (h.fixed _ l p hit))

theorem EncoderEntry.loaded (r : FrToBytes.X86_64.Image) :
    Crypto.Poly1305.X86_64.loaded r.bytes (r.address (encodeBase base)) u := by
  intro j fit
  have l : FrToBytes.X86_64.imageRegion (encodeBase base) r ∈ fixedRegions profile base s := encoder_image_listed r
  exact (congrArg UInt8.ofBitVec (h.fixed _ l _ (caller_region_contains_offset _ (c.fixedValid _ l) j fit))).trans
    (c.encoderCode r j fit)

theorem EncoderEntry.constant_word (i : Nat) (hi : i+8 ≤ 40) :
    constantWord u (encodeProduct base) i = constantWord s (encodeProduct base) i := by
  rw [constantWord,constantWord,byteView_read64,byteView_read64,BitVec.ofNat_add,← BitVec.add_assoc]
  exact h.word c constants_listed i hi

include im
theorem EncoderEntry.correction :
    FrMul.pack (correctionConstants u (encodeProduct base)) = modulus := by
  unfold correctionConstants
  rw [h.constant_word c 0 (by decide),h.constant_word c 8 (by decide),
    h.constant_word c 16 (by decide),h.constant_word c 24 (by decide)]
  exact im.modulusMatch


end Crypto.Kzg.ExtendedCells.X86_64
