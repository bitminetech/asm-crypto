import Proofs.HMACSHA256.RegionSlice
import Proofs.HMACSHA256.ARM64Frame
import Proofs.KzgFrMul.ARMEqual

namespace Crypto.Kzg.FrInverse.ARM64

open Arm64
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64
  (writeWords read64_eq_of_cells writeWords_outside)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs)

theorem read_block (m : Arm64.Memory) (region : Region) (valid : region.Valid)
    (read : ∀ p, region.Contains p → m.canRead p 1 = true) (width : 32 ≤ region.bytes) :
    ReadBlock m region.base := by
  have limb (off : Nat) (fit : off + 8 ≤ 32) := caller_region_read m region valid read off 8 (fit.trans width)
  exact ⟨by simpa using limb 0 (by decide), limb 8 (by decide), limb 16 (by decide), limb 24 (by decide)⟩

theorem write_block (m : Arm64.Memory) (region : Region) (valid : region.Valid)
    (write : ∀ p, region.Contains p → m.canWrite p 1 = true) (width : 32 ≤ region.bytes) :
    WriteBlock m region.base := by
  have limb (off : Nat) (fit : off + 8 ≤ 32) := caller_region_write m region valid write off 8 (fit.trans width)
  exact ⟨by simpa using limb 0 (by decide), limb 8 (by decide), limb 16 (by decide), limb 24 (by decide)⟩

theorem write_other_word (m : Arm64.Memory) (words : Nat → BitVec 64) (n : Nat) (dst src : Region)
    (size : dst.bytes = 8 * n) (dv : dst.Valid) (sv : src.Valid) (apart : dst.Disjoint src)
    (off : Nat) (fits : off + 8 ≤ src.bytes) :
    (writeWords m dst.base words n).read64 (src.base + BitVec.ofNat 64 off) =
      m.read64 (src.base + BitVec.ofNat 64 off) := by
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have source : src.Contains (src.base + BitVec.ofNat 64 (off + j.val)) :=
    caller_region_contains_offset src sv _ (by have := j.isLt; omega)
  have outside : ¬dst.Contains (src.base + BitVec.ofNat 64 (off + j.val)) :=
    fun dest => apart _ ⟨dest, source⟩
  have distance := caller_outside_delta dst dv _ outside
  rw [size] at distance
  exact writeWords_outside _ _ _ n _ distance

theorem write_other_words (m : Arm64.Memory) (words : Nat → BitVec 64) (n : Nat) (dst src : Region)
    (size : dst.bytes = 8 * n) (dv : dst.Valid) (sv : src.Valid) (apart : dst.Disjoint src)
    (fits : 32 ≤ src.bytes) :
    readLimbs (writeWords m dst.base words n) src.base = readLimbs m src.base := by
  have same (off : Nat) (inside : off + 8 ≤ 32) :=
    write_other_word m words n dst src size dv sv apart off (inside.trans fits)
  have a := same 0 (by decide)
  change (writeWords m dst.base words n).read64 (src.base + 0#64) = _ at a
  rw [BitVec.add_zero] at a
  simp only [readLimbs, a, same 8 (by decide), same 16 (by decide), same 24 (by decide)]

end Crypto.Kzg.FrInverse.ARM64
