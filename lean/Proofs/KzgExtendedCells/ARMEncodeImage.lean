import Proofs.KzgExtendedCells.ARMEncoder
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ExtendedCells.ARM64
open Arm64 (State)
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

def encodeProduct (base : Word) := FrCanonical.ARM64.multiplyBase (FrToBytes.ARM64.canonicalBase (encodeBase base))
abbrev encodePool (base : Word) := FrToBytes.ARM64.constantsRegion (encodeBase base)

structure EncoderImage (base : Word) (s : State) : Prop where
  poolAlign : (encodePool base).base.toNat % 8 = 0
  modulusMatch : readLimbs s.mem (encodePool base).base = modulusWords
  inverse : s.mem.read64 ((encodePool base).base + 32#64) = BitVec.ofNat 64 negInverse

variable {base : Word} {s u : State} {i : Nat} (c : Invocation base s)
    (h : EncoderEntry base s u i) (im : EncoderImage base s)
include c h

theorem EncoderEntry.room : 256 ≤ (u.sp).toNat := by
  have := c.enoughStack
  rw [h.stack]
  unfold localStack
  rw [BitVec.toNat_sub_of_le (by change 96 ≤ (s.sp).toNat;omega)]
  change 256 ≤ (s.sp).toNat - 96
  omega

theorem EncoderEntry.align : (u.sp).toNat % 16 = 0 := by
  have a := c.enoughStack
  have b := c.stackAlign
  rw [h.stack]
  unfold localStack
  rw [BitVec.toNat_sub_of_le (by change 96 ≤ (s.sp).toNat;omega)]
  change ((s.sp).toNat - 96) % 16 = 0
  omega



theorem EncoderEntry.word {r : Region} (l : r ∈ fixedRegions base s) (j : Nat) (width : j + 8 ≤ r.bytes) :
    u.mem.read64 (r.base + BitVec.ofNat 64 j) = s.mem.read64 (r.base + BitVec.ofNat 64 j) :=
  BatchInverse.load_same _ (c.fixedValid _ l) _ width (fun p hit => h.fixed _ l p hit)

theorem EncoderEntry.block {r : Region} (l : r ∈ fixedRegions base s) (width : 32 ≤ r.bytes) :
    readLimbs u.mem r.base = readLimbs s.mem r.base :=
  block_read_same _ (c.fixedValid _ l) width (fun p hit => h.fixed _ l p hit)

theorem EncoderEntry.loaded (tag : FrToBytes.ARM64.Image) :
    (FrToBytes.ARM64.imageAt (encodeBase base) tag).CodeLoaded u.mem := by
  apply Crypto.ARM64.Imported.codeLoaded_of_cells (c.code (.encode tag))
  intro j hj
  cases tag
  · have l : FrToBytes.ARM64.codeRegion (encodeBase base) ∈ fixedRegions base s :=
      encoder_listed (by simp [encoderRegions])
    exact h.fixed _ l _ (caller_region_contains_offset _ (c.fixedValid _ l) j hj)
  · have l : FrToBytes.ARM64.canonicalRegion (encodeBase base) ∈ fixedRegions base s :=
      encoder_listed (by simp [encoderRegions])
    exact h.fixed _ l _ (caller_region_contains_offset _ (c.fixedValid _ l) j hj)
  · have l : FrToBytes.ARM64.multiplyRegion (encodeBase base) ∈ fixedRegions base s :=
      encoder_listed (by simp [encoderRegions])
    exact h.fixed _ l _ (caller_region_contains_offset _ (c.fixedValid _ l) j hj)

include im
theorem EncoderEntry.correction : readLimbs u.mem (encodePool base).base = modulusWords := by
  rw [h.block c constants_listed (by change 32 ≤ 40;decide)]
  exact im.modulusMatch

theorem EncoderEntry.inverse :
    u.mem.read64 ((encodePool base).base + 32#64) = BitVec.ofNat 64 negInverse :=
  (h.word c constants_listed 32 (by change 32+8 ≤ 40;decide)).trans im.inverse


end Crypto.Kzg.ExtendedCells.ARM64
