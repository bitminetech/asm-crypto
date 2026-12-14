import Proofs.Secp256k1ModPow.ARMTransfers
import Proofs.BlsFp2Add.MemoryFrame

namespace Crypto.Secp256k1.ModPow.ARM64

open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs wordAt writeLimbs)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_canRead writeWords_canWrite writeWords_outside)

theorem limbs_written (m : Arm64.Memory) (base : BitVec 64) (w : Words) :
    readLimbs (writeLimbs m base w) base = w := by
  have word (i : Nat) (inside : i < 4) := writeWords_word m base (wordAt w) 4 i inside (by decide)
  have first := word 0 (by decide)
  rw [show BitVec.ofNat 64 (8 * 0) = 0#64 by rfl, BitVec.add_zero] at first
  change Words.mk ((writeLimbs m base w).read64 base) ((writeLimbs m base w).read64 (base + 8#64))
    ((writeLimbs m base w).read64 (base + 16#64)) ((writeLimbs m base w).read64 (base + 24#64)) = w
  unfold writeLimbs
  rw [first, word 1 (by decide), word 2 (by decide), word 3 (by decide)]
  cases w
  rfl

theorem limbs_preserved (m : Arm64.Memory) (dst src : Region) (w : Words) (offset : Nat)
    (writes : 32 ≤ dst.bytes) (reads : offset + 32 ≤ src.bytes) (vd : dst.Valid) (vs : src.Valid)
    (disjoint : dst.Disjoint src) :
    readLimbs (writeLimbs m dst.base w) (src.base + BitVec.ofNat 64 offset) =
      readLimbs m (src.base + BitVec.ofNat 64 offset) := by
  have word (delta : Nat) (fits : delta + 8 ≤ 32) :=
    Crypto.BlsFp2Add.word_read_after_disjoint_writes m dst src (wordAt w) 4 writes vd vs disjoint
      (offset + delta) (by omega)
  simp only [BitVec.ofNat_add, writeLimbs] at *
  have first := word 0 (by decide)
  rw [BitVec.add_zero] at first
  have changeMem := word 8 (by decide)
  have mid := word 16 (by decide)
  have last := word 24 (by decide)
  simp only [BitVec.ofNat_add, ← BitVec.add_assoc] at changeMem mid last
  unfold readLimbs
  rw [first, changeMem, mid, last]

theorem cells_preserved (m : Arm64.Memory) (dst : Region) (w : Words) (p : BitVec 64)
    (writes : 32 ≤ dst.bytes) (valid : dst.Valid) (away : ¬ dst.Contains p) :
    (writeLimbs m dst.base w).cells p = m.cells p :=
  writeWords_outside m dst.base (wordAt w) 4 p (writes.trans (caller_outside_delta _ valid p away))

theorem assigned_reads (m : Arm64.Memory) (base : BitVec 64) (w : Words) (src : BitVec 64)
    (read : ReadBlock m src) : ReadBlock (writeLimbs m base w) src := by
  unfold writeLimbs
  exact ⟨writeWords_canRead _ _ _ _ _ _ read.first, writeWords_canRead _ _ _ _ _ _ read.second,
    writeWords_canRead _ _ _ _ _ _ read.third, writeWords_canRead _ _ _ _ _ _ read.fourth⟩

theorem assigned_writes (m : Arm64.Memory) (base : BitVec 64) (w : Words) (dst : BitVec 64)
    (write : WriteBlock m dst) : WriteBlock (writeLimbs m base w) dst := by
  constructor <;> simpa only [writeLimbs, writeWords_canWrite] using
    (by first | exact write.first | exact write.second | exact write.third | exact write.fourth)

end Crypto.Secp256k1.ModPow.ARM64
