import Proofs.KzgChallenge.ARMCopy

namespace Crypto.Kzg.Challenge.ARM64

open Arm64 (State Reg)
open Crypto.HMACSHA256.ARM64
open Crypto.ARM64.Imported

def copyBlocks (s : State) : Nat → State
  | 0 => s
  | n + 1 => runDecoded copyBlobBlock (copyBlocks s n)

structure BlobCopyGrants (s : State) (blocks : Nat) : Prop where
  reads : ∀ i < 2 * blocks,
    s.mem.canRead (s.readReg64 .x11 + BitVec.ofNat 64 (8 * i)) 8 = true
  writes : ∀ i < 2 * blocks,
    s.mem.canWrite (s.readReg64 .x10 + BitVec.ofNat 64 (8 * i)) 8 = true
  disjoint : ∀ i < 16 * blocks,
    16 * blocks ≤ (s.readReg64 .x11 + BitVec.ofNat 64 i - s.readReg64 .x10).toNat

def blobWord (s : State) (i : Nat) : BitVec 64 :=
  s.mem.read64 (s.readReg64 .x11 + BitVec.ofNat 64 (8 * i))

structure BlobCopyPrefix (s out : State) (blocks done : Nat) : Prop where
  source : out.readReg64 .x11 = s.readReg64 .x11 + BitVec.ofNat 64 (16 * done)
  dest : out.readReg64 .x10 = s.readReg64 .x10 + BitVec.ofNat 64 (16 * done)
  count : out.readReg64 .x12 = BitVec.ofNat 64 (blocks - done)
  other : ∀ r : Reg, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 →
    out.readReg64 r = s.readReg64 r
  stack : out.sp = s.sp
  live : out.status = s.status
  pc : out.pc = s.pc + if done = blocks then 16 else 0
  memory : out.mem = writeWords s.mem (s.readReg64 .x10) (blobWord s) (2 * done)

private theorem word_offset (base : BitVec 64) (i : Nat) :
    base + BitVec.ofNat 64 (16 * i) + 8#64 = base + BitVec.ofNat 64 (8 * (2 * i + 1)) := by
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 8 = (8#64) from rfl, ← BitVec.ofNat_add]
  exact congrArg (fun n : Nat => base + BitVec.ofNat 64 n) (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem blob_copy_prefix (s : State) (blocks done : Nat) (positive : 0 < blocks)
    (small : 16 * blocks < 2 ^ 64) (fits : done ≤ blocks)
    (count : s.readReg64 .x12 = BitVec.ofNat 64 blocks) (grants : BlobCopyGrants s blocks) :
    BlobCopyPrefix s (copyBlocks s done) blocks done := by
  induction done with
  | zero =>
    refine ⟨by simp [copyBlocks], by simp [copyBlocks], by simpa [copyBlocks] using count,
      fun _ _ _ _ _ _ => rfl, rfl, rfl, ?_, rfl⟩
    simp [copyBlocks, show (0 : Nat) ≠ blocks by omega]
  | succ done ih =>
    have prev := ih (by omega)
    let t := copyBlocks s done
    let result := runDecoded copyBlobBlock t
    have offset : 8 * (2 * done) = 16 * done := by omega
    have src0 : t.readReg64 .x11 = s.readReg64 .x11 + BitVec.ofNat 64 (8 * (2 * done)) := by
      rw [offset]; exact prev.source
    have src1 : t.readReg64 .x11 + 8#64 =
        s.readReg64 .x11 + BitVec.ofNat 64 (8 * (2 * done + 1)) := by
      rw [prev.source, word_offset]
    have dst0 : t.readReg64 .x10 = s.readReg64 .x10 + BitVec.ofNat 64 (8 * (2 * done)) := by
      rw [offset]; exact prev.dest
    have dst1 : t.readReg64 .x10 + 8#64 =
        s.readReg64 .x10 + BitVec.ofNat 64 (8 * (2 * done + 1)) := by
      rw [prev.dest, word_offset]
    have ready : CopyBlockGrants t := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [src0, prev.memory]
        exact writeWords_canRead _ _ _ _ _ _ (grants.reads _ (by omega))
      · rw [src1, prev.memory]
        exact writeWords_canRead _ _ _ _ _ _ (grants.reads _ (by omega))
      · rw [dst0, prev.memory, writeWords_canWrite]
        exact grants.writes _ (by omega)
      · rw [dst1, prev.memory, writeWords_canWrite]
        exact grants.writes _ (by omega)
    have effect : CopyBlockResult t result := copy_block_result t ready
    have getWord (i : Nat) (hi : i < 2 * blocks) :
        t.mem.read64 (s.readReg64 .x11 + BitVec.ofNat 64 (8 * i)) = blobWord s i := by
      apply read64_eq_of_cells
      intro byte
      rw [prev.memory, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply writeWords_outside
      exact Nat.le_trans (by omega) (grants.disjoint _ (by have := byte.isLt; omega))
    have subtract : BitVec.ofNat 64 (blocks - done) - 1#64 =
        BitVec.ofNat 64 (blocks - (done + 1)) := by
      rw [← show BitVec.ofNat 64 1 = 1#64 from rfl,
        BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)]
      congr 1
    have last : t.readReg64 .x12 = 1#64 ↔ done + 1 = blocks := by
      rw [prev.count]
      constructor
      · intro same
        have v := congrArg BitVec.toNat same
        change (BitVec.ofNat 64 (blocks - done)).toNat = 1 at v
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at v
        omega
      · intro equal
        have calcCount : blocks - done = 1 := by omega
        rw [calcCount]
    change BlobCopyPrefix s result blocks (done + 1)
    refine ⟨?_, ?_, effect.count.trans (prev.count ▸ subtract),
      fun r a b c d e => (effect.other r a b c d e).trans (prev.other r a b c d e),
      effect.stack.trans prev.stack, effect.live.trans prev.live, ?_, ?_⟩
    · rw [effect.source, prev.source, BitVec.add_assoc, ← show BitVec.ofNat 64 16 = 16#64 from rfl,
        ← BitVec.ofNat_add]
      congr 1
    · rw [effect.dest, prev.dest, BitVec.add_assoc, ← show BitVec.ofNat 64 16 = 16#64 from rfl,
        ← BitVec.ofNat_add]
      congr 1
    · rw [effect.pc, prev.pc, if_neg (show done ≠ blocks by omega)]
      simp [last]
    · rw [effect.memory, src1, src0, dst1, dst0, getWord _ (by omega), getWord _ (by omega), prev.memory]
      have n : 2 * (done + 1) = 2 * done + 1 + 1 := by omega
      rw [n]
      rfl

theorem blob_copy_bytes (s : State) (blocks : Nat) (positive : 0 < blocks)
    (small : 16 * blocks < 2 ^ 64) (count : s.readReg64 .x12 = BitVec.ofNat 64 blocks)
    (grants : BlobCopyGrants s blocks) (i : Nat) (hi : i < 16 * blocks) :
    (copyBlocks s blocks).mem.read8 (s.readReg64 .x10 + BitVec.ofNat 64 i) =
      s.mem.read8 (s.readReg64 .x11 + BitVec.ofNat 64 i) := by
  let j := i / 8
  let k : Fin 8 := ⟨i % 8, by omega⟩
  have splitIndex : 8 * j + k.val = i := by dsimp [j, k]; omega
  have effect := blob_copy_prefix s blocks blocks positive small (Nat.le_refl _) count grants
  have octet := writeWords_byte s.mem (s.readReg64 .x10) (blobWord s) (2 * blocks) j k
    (by dsimp [j]; omega) (by omega)
  rw [blobWord, read64_byte, BitVec.add_assoc, ← BitVec.ofNat_add, splitIndex,
    BitVec.add_assoc, ← BitVec.ofNat_add, splitIndex] at octet
  rw [effect.memory]
  exact octet

end Crypto.Kzg.Challenge.ARM64
