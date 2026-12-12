import Proofs.Ed25519Sign.X86RootReduction
import Proofs.Ed25519Sign.X86Product

namespace Crypto.Ed25519.Sign.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.ScalarReduce.X86_64 (blockAt blockAt_words)
open Crypto.Ed25519.ScalarReduce (modulusWords)
open Crypto.Ed25519.ScalarReduce.ARM64 (modulusLimbs order_words radix_squared_words)
open Crypto.Ed25519.ScalarAdd (order orderBytes)
open Crypto.P256.ModMul (Modulus radix)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open EthLib.Base.ByteOrder (ofLE toLE)

theorem block_value (m : Mem) (p : Val) : ofLE (blockAt m p) = (readLimbs m p).value := by
  rw [blockAt_words, Crypto.Ed25519.ScalarReduce.ARM64.words_decode]

theorem block_bound {m : Mem} {p : Val} {bs : Vector UInt8 32}
    (value : blockAt m p = bs) (bound : ofLE bs < order) : (readLimbs m p).value < order := by
  rwa [← block_value, value]

theorem readPooledLimbs {m : Mem} (base : Val)
    (words : ∀ i : Fin 17, m.readSize .q (base + BitVec.ofNat 64 (8 * i.val)) =
      BitVec.ofNat 64 modulusWords[i.val]!)
    (off : Nat) (within : off + 4 ≤ 17) :
    readLimbs m (base + BitVec.ofNat 64 (8 * off)) = modulusLimbs off := by
  have known (j : Nat) (bound : j < 4) :
      m.readSize .q (base + BitVec.ofNat 64 (8 * off) + BitVec.ofNat 64 (8 * j)) =
        BitVec.ofNat 64 modulusWords[off + j]! := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]
    exact words ⟨off + j, by omega⟩
  have first : m.readSize .q (base + BitVec.ofNat 64 (8 * off)) =
      BitVec.ofNat 64 modulusWords[off]! := by simpa using known 0 (by decide)
  simp only [readLimbs, modulusLimbs, first, known 1 (by decide), known 2 (by decide), known 3 (by decide),
    Nat.reduceMul]

theorem Reduction.Resources.pool {base scope phys s} (t : Reduction.Resources base scope phys s) :
    (readLimbs s.mem (modulusBase base)).value = order ∧
    Modulus (readLimbs s.mem (modulusBase base)).value (s.mem.readSize .q (modulusBase base + 32#64)).toNat ∧
    (readLimbs s.mem (modulusBase base + 72#64)).value = radix ^ 2 % order := by
  have known := t.tableWords
  rw [Reduction.pool_layout] at known
  have o := readPooledLimbs _ known 0 (by decide)
  have i := known 4
  have sq := readPooledLimbs _ known 9 (by decide)
  simp only [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at o
  have n := (congrArg Crypto.P256.ModAdd.Words.value o).trans order_words
  refine ⟨n, ?_, (congrArg Crypto.P256.ModAdd.Words.value sq).trans radix_squared_words⟩
  rw [n]
  change s.mem.readSize .q (modulusBase base + 32#64) = _ at i
  rw [i]
  exact ⟨by decide +kernel, by decide +kernel⟩

theorem Reduction.Resources.poolBytes {base scope phys s} (t : Reduction.Resources base scope phys s) :
    blockAt s.mem (modulusBase base) = orderBytes ∧
      blockAt s.mem (modulusBase base + 72#64) = montgomeryR2 := by
  refine ⟨?_, ?_⟩
  · rw [blockAt_words, t.pool.1]; rfl
  · rw [blockAt_words, t.pool.2.2]; rfl

theorem Cursor.dispatchBlock {profile base scope initial s stage}
    (a : EntryInput profile base scope initial) (r : Cursor base initial s (stageStart stage))
    (target : canonical (childBase base stage) = true)
    (pos : Nat) (fit : 1176 + pos + 32 ≤ 1712) :
    blockAt (childEntry stage s).mem (s.regs.get .rsp + BitVec.ofNat 64 pos) = localBlock s pos := by
  apply blockAt_agrees
  intro i
  refine a.dispatchKeeps stage r.stack r.pc r.live target _ ?_
  exact r.blockDisjoint a pos 1168 8 fit (by decide) (.inr (by omega)) _
    (r.inBlock a pos fit i)

end Crypto.Ed25519.Sign.X86_64
