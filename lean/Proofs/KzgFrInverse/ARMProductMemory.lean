import Proofs.KzgFrInverse.ARMLinked

namespace Crypto.Kzg.FrInverse.ARM64

open Arm64
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64
  (writeWords_canRead writeWords_canWrite writeWords_word writeWords_outside read64_eq_of_cells)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs wordAt)
open Crypto.Kzg.FrMul (negInverse referenceValue)
open Crypto.Kzg.FrSub (modulus modulusWords)

def accumulatorRegion (s : State) : Region := ⟨s.sp, 32⟩
def inputCopyRegion (s : State) : Region := ⟨s.sp + 32#64, 32⟩
def poolRegion (base : Word) : Region := Crypto.Kzg.FrMul.ARM64.modulusRegion (productBase base)

theorem written_limbs (memory : Arm64.Memory) (address : Word) (words : Words) :
    readLimbs (writeLimbs memory address words) address = words := by
  have limb (i : Fin 4) :
      (writeLimbs memory address words).read64 (address + BitVec.ofNat 64 (8 * i.val)) = wordAt words i.val :=
    writeWords_word memory address (wordAt words) 4 i.val i.isLt (by decide)
  have a := limb 0
  have b := limb 1
  have c := limb 2
  have d := limb 3
  cases words
  simp [readLimbs, wordAt] at a b c d ⊢
  exact ⟨a,b,c,d⟩

theorem write_read_other (memory : Arm64.Memory) (words : Words) (dst other : Region)
    (width : dst.bytes = 32) (dv : dst.Valid) (ov : other.Valid)
    (apart : dst.Disjoint other) (off : Nat) (fits : off + 8 ≤ other.bytes) :
    (writeLimbs memory dst.base words).read64 (other.base + BitVec.ofNat 64 off) =
      memory.read64 (other.base + BitVec.ofNat 64 off) := by
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have source : other.Contains (other.base + BitVec.ofNat 64 (off + j.val)) :=
    caller_region_contains_offset other ov _ (by have := j.isLt; omega)
  have outside : ¬dst.Contains (other.base + BitVec.ofNat 64 (off + j.val)) :=
    fun dest => apart _ ⟨dest, source⟩
  have distance := caller_outside_delta dst dv _ outside
  rw [width] at distance
  exact writeWords_outside _ _ _ 4 _ distance

theorem write_limbs_other (memory : Arm64.Memory) (words : Words) (dst other : Region)
    (width : dst.bytes = 32) (dv : dst.Valid) (ov : other.Valid)
    (apart : dst.Disjoint other) (fits : 32 ≤ other.bytes) :
    readLimbs (writeLimbs memory dst.base words) other.base = readLimbs memory other.base := by
  have same (off : Nat) (inside : off + 8 ≤ 32) :=
    write_read_other memory words dst other width dv ov apart off (inside.trans fits)
  have a := same 0 (by decide)
  change (writeLimbs memory dst.base words).read64 (other.base + 0#64) = _ at a
  rw [BitVec.add_zero] at a
  simp only [readLimbs, a, same 8 (by decide), same 16 (by decide), same 24 (by decide)]

structure ProductMemory (base : Word) (s : State) : Prop where
  leftRead : ReadBlock s.mem s.sp
  copyRead : ReadBlock s.mem (s.sp + 32#64)
  leftWrite : WriteBlock s.mem s.sp
  poolRead : ReadBlock s.mem (poolRegion base).base
  poolInverseRead : s.mem.canRead ((poolRegion base).base + 32#64) 8 = true
  poolValues : readLimbs s.mem (poolRegion base).base = modulusWords
  poolInverse : s.mem.read64 ((poolRegion base).base + 32#64) = BitVec.ofNat 64 negInverse
  leftCanonical : (readLimbs s.mem s.sp).value < modulus
  copyCanonical : (readLimbs s.mem (s.sp + 32#64)).value < modulus

theorem ProductMemory.operands {base : Word} {s : State} (memory : ProductMemory base s) (site : ProductSite)
    (pc : s.pc = powerBase base + BitVec.ofNat 64 site.prepareOffset) :
    Crypto.Kzg.FrMul.ARM64.Operands (site.callee s) := by
  rcases site.enter s (powerBase base) pc with ⟨entry, _, dst, left, right, mem, _, _⟩
  have pool : Crypto.Kzg.FrMul.ARM64.constantAddr (site.callee s) = (poolRegion base).base := by
    rw [Crypto.Kzg.FrMul.ARM64.constantAddr, entry]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem, left]; exact memory.leftRead
  · rw [mem, right]
    cases site
    · simpa [ProductSite.rightOffset] using memory.leftRead
    · exact memory.copyRead
  · rw [mem, pool]; exact memory.poolRead
  · rw [mem, pool]; exact memory.poolValues
  · rw [mem, pool]; exact memory.poolInverseRead
  · rw [mem, pool]; exact memory.poolInverse
  · rw [mem, dst]; exact memory.leftWrite
  · rw [mem, right]
    cases site
    · simpa [ProductSite.rightOffset] using memory.leftCanonical
    · exact memory.copyCanonical

structure ProductAreas (base : Word) (s : State) : Prop where
  acc : (accumulatorRegion s).Valid
  copy : (inputCopyRegion s).Valid
  pool : (poolRegion base).Valid
  separateCopy : (accumulatorRegion s).Disjoint (inputCopyRegion s)
  separatePool : (accumulatorRegion s).Disjoint (poolRegion base)

theorem ProductAreas.same_stack {base : Word} {s t : State} (areas : ProductAreas base s)
    (sp : t.sp = s.sp) : ProductAreas base t := by
  have acc : accumulatorRegion t = accumulatorRegion s := by simp [accumulatorRegion, sp]
  have copy : inputCopyRegion t = inputCopyRegion s := by simp [inputCopyRegion, sp]
  refine ⟨acc.symm ▸ areas.acc, copy.symm ▸ areas.copy, areas.pool, ?_, ?_⟩
  · rw [acc, copy]; exact areas.separateCopy
  · rw [acc]; exact areas.separatePool

private theorem written_read_block (old : Arm64.Memory) (dst source : Word) (words : Words)
    (read : ReadBlock old source) : ReadBlock (writeLimbs old dst words) source :=
  ⟨writeWords_canRead _ _ _ _ _ _ read.first, writeWords_canRead _ _ _ _ _ _ read.second,
   writeWords_canRead _ _ _ _ _ _ read.third, writeWords_canRead _ _ _ _ _ _ read.fourth⟩

attribute [local irreducible] ProductSite.result

theorem ProductMemory.after_product {base : Word} {s : State} (memory : ProductMemory base s)
    (areas : ProductAreas base s) (site : ProductSite)
    (pc : s.pc = powerBase base + BitVec.ofNat 64 site.prepareOffset) :
    let t := site.result s
    (∃ words : Words, t.mem = writeLimbs s.mem s.sp words) ∧
      ProductMemory base t ∧ (readLimbs t.mem (t.sp + 32#64)) = readLimbs s.mem (s.sp + 32#64) ∧
      (readLimbs t.mem t.sp).value = referenceValue (readLimbs s.mem s.sp).value
        (readLimbs s.mem (s.sp + site.rightOffset.zeroExtend 64)).value := by
  obtain ⟨words, mem, product, _, _, sp, _⟩ :=
    site.serial_product s (powerBase base) pc (memory.operands site pc)
  dsimp only
  have copy : readLimbs (writeLimbs s.mem s.sp words) (s.sp + 32#64) =
      readLimbs s.mem (s.sp + 32#64) :=
    write_limbs_other s.mem words (accumulatorRegion s) (inputCopyRegion s)
      rfl areas.acc areas.copy areas.separateCopy (by change 32 ≤ 32; decide)
  have pool : readLimbs (writeLimbs s.mem s.sp words) (poolRegion base).base =
      readLimbs s.mem (poolRegion base).base :=
    write_limbs_other s.mem words (accumulatorRegion s) (poolRegion base)
      rfl areas.acc areas.pool areas.separatePool (by change 32 ≤ 40; decide)
  have inverse : (writeLimbs s.mem s.sp words).read64 ((poolRegion base).base + 32#64) =
      s.mem.read64 ((poolRegion base).base + 32#64) :=
    write_read_other s.mem words (accumulatorRegion s) (poolRegion base)
      rfl areas.acc areas.pool areas.separatePool 32 (by change 40 ≤ 40; decide)
  have canonical : words.value < modulus := by
    rw [product]
    exact Nat.mod_lt _ (by decide)
  refine ⟨⟨words, mem⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [mem, sp]; exact written_read_block _ _ _ _ memory.leftRead
  · rw [mem, sp]; exact written_read_block _ _ _ _ memory.copyRead
  · simp only [mem, sp]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [writeLimbs, writeWords_canWrite] using memory.leftWrite.first
    · simpa only [writeLimbs, writeWords_canWrite] using memory.leftWrite.second
    · simpa only [writeLimbs, writeWords_canWrite] using memory.leftWrite.third
    · simpa only [writeLimbs, writeWords_canWrite] using memory.leftWrite.fourth
  · rw [mem]; exact written_read_block _ _ _ _ memory.poolRead
  · rw [mem]; exact writeWords_canRead _ _ _ _ _ _ memory.poolInverseRead
  · rw [mem]; exact pool.trans memory.poolValues
  · rw [mem]; exact inverse.trans memory.poolInverse
  · simpa only [mem, sp, written_limbs] using canonical
  · simpa only [mem, sp, copy] using memory.copyCanonical
  · simpa only [mem, sp] using copy
  · simpa only [mem, sp, written_limbs] using product

end Crypto.Kzg.FrInverse.ARM64
