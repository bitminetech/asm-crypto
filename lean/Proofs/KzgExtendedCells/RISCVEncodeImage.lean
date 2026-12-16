import Proofs.KzgExtendedCells.RISCVEncoder
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ExtendedCells.RISCV64
open Crypto.RISCV64 (CPU Addr)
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

open Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (read8_of_cell canExec_cells_eq)
def encodeProduct (base : Addr) := FrCanonical.RISCV64.multiplyBase (FrToBytes.RISCV64.canonicalBase (encodeBase base))
abbrev encodePool (base : Addr) := FrToBytes.RISCV64.constantsRegion (encodeBase base)

structure EncoderImage (base : Addr) (s : CPU) : Prop where
  poolAlign : (encodePool base).base.toNat % 8 = 0
  modulusMatch : readLimbs s.mem (encodePool base).base = modulusWords
  inverse : s.mem.read64 ((encodePool base).base + 32#64) = BitVec.ofNat 64 negInverse
  aligned : ∀ r : FrToBytes.RISCV64.Image, (r.address (encodeBase base)).toNat % 2 = 0
  suffix : ∀ (r : FrToBytes.RISCV64.Image) (j : Fin 2),
    s.mem.read8 (r.address (encodeBase base) + BitVec.ofNat 64 (byteLength r.bytes + j.val)) = r.suffix[j.val]!.toBitVec

variable {base : Addr} {s u : CPU} {i : Nat} (c : Invocation base s)
    (h : EncoderEntry base s u i) (im : EncoderImage base s)
include c h

theorem EncoderEntry.room : 368 ≤ (u.reg 2#5).toNat := by
  have := c.enoughStack
  rw [h.stack]

  rw [BitVec.toNat_sub_of_le (by change 112 ≤ (s.reg 2#5).toNat;omega)]
  change 368 ≤ (s.reg 2#5).toNat - 112
  omega

theorem EncoderEntry.align : (u.reg 2#5).toNat % 16 = 0 := by
  have a := c.enoughStack
  have b := c.stackAlign
  rw [h.stack]

  rw [BitVec.toNat_sub_of_le (by change 112 ≤ (s.reg 2#5).toNat;omega)]
  change ((s.reg 2#5).toNat - 112) % 16 = 0
  omega



theorem EncoderEntry.word {r : Region} (l : r ∈ constants base s) (j : Nat) (width : j + 8 ≤ r.bytes) :
    u.mem.read64 (r.base + BitVec.ofNat 64 j) = s.mem.read64 (r.base + BitVec.ofNat 64 j) :=
  BatchInverse.load_same _ (c.poolValid _ l) _ width (fun p hit => h.fixed p (.inr (.inr (.inr ⟨_,l,hit⟩))))

theorem EncoderEntry.block {r : Region} (l : r ∈ constants base s) (width : 32 ≤ r.bytes) :
    readLimbs u.mem r.base = readLimbs s.mem r.base :=
  block_read_same _ (c.poolValid _ l) width (fun p hit => h.fixed p (.inr (.inr (.inr ⟨_,l,hit⟩))))

theorem EncoderEntry.code_cell (r : FrToBytes.RISCV64.Image) (j : Nat) (fit : j < byteLength r.bytes + 2) :
    u.mem.cells (r.address (encodeBase base) + BitVec.ofNat 64 j) =
      s.mem.cells (r.address (encodeBase base) + BitVec.ofNat 64 j) :=
  h.fixed _ (.inr (.inr (.inr ⟨_, encoder_image_listed r,
    caller_region_contains_offset _ (c.poolValid _ (encoder_image_listed r)) j fit⟩)))

theorem EncoderEntry.loaded (r : FrToBytes.RISCV64.Image) :
    Crypto.Poly1305.RISCV64.loaded r.bytes (r.address (encodeBase base)) u := by
  intro j fit
  exact (congrArg UInt8.ofBitVec (read8_of_cell _ (h.code_cell c r j (by omega)))).trans (c.encoderBytes r j fit)

theorem EncoderEntry.code_place (env : Environment base s) (r : FrToBytes.RISCV64.Image) :
    ChunkCodePlacement r.bytes (r.address (encodeBase base)) u.mem :=
  ⟨(env.encoderPlacement r).window, (canExec_cells_eq _ _ _ _ (h.code_cell c r)).trans
    (env.encoderPlacement r).executable,(env.encoderPlacement r).packed⟩


include im
theorem EncoderEntry.correction : readLimbs u.mem (encodePool base).base = modulusWords := by
  rw [h.block c constants_listed (by change 32 ≤ 40;decide)]
  exact im.modulusMatch

theorem EncoderEntry.inverse :
    u.mem.read64 ((encodePool base).base + 32#64) = BitVec.ofNat 64 negInverse :=
  (h.word c constants_listed 32 (by change 32+8 ≤ 40;decide)).trans im.inverse


end Crypto.Kzg.ExtendedCells.RISCV64
