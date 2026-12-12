import Proofs.KzgFrInverse.ARMLimbMemory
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
