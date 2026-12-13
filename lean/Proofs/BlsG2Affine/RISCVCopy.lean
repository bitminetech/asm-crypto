import Proofs.BlsFp12Conjugate.RISCVCopyStep
import Proofs.BlsFp12Conjugate.CopyMemory
import Proofs.BlsG2Affine.RISCVCode

namespace Crypto.BlsG2Affine.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion source_word)
open Crypto.BlsFp12Conjugate.RISCV64 (source target copy_iteration)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.HMACSHA256.ARM64 (writeWords)

def runCopy (s : CPU) : Nat → CPU
  | 0 => s
  | n + 1 => runDecoded copyLoop (runCopy s n)

structure CopyEffect (s out : CPU) (n : Nat) : Prop where
  memory : out.mem = copyWords s.mem (target s) (source s) n
  pc : out.pc = (if n = 12 then s.pc + 18#64 else s.pc)
  src : source out = source s + BitVec.ofNat 64 (8 * n)
  dst : target out = target s + BitVec.ofNat 64 (8 * n)
  count : out.reg 7#5 = 12#64 - BitVec.ofNat 64 n
  stack : out.reg 2#5 = s.reg 2#5
  dstSaved : out.reg 9#5 = s.reg 9#5
  srcSaved : out.reg 18#5 = s.reg 18#5

private theorem last_word (n : Nat) (fit : n < 12) :
    (12#64 - BitVec.ofNat 64 n = 1#64) ↔ n + 1 = 12 := by
  constructor
  · intro h
    have word : 12#64 = BitVec.ofNat 64 (n + 1) := by
      rw [BitVec.ofNat_add]
      have restore := BitVec.sub_add_cancel (12#64) (BitVec.ofNat 64 n)
      rw [h, BitVec.add_comm] at restore
      exact restore.symm
    have values := congrArg BitVec.toNat word
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n + 1 < 2 ^ 64)] at values
    omega
  · intro h
    have : n = 11 := by omega
    subst n
    decide

set_option maxRecDepth 10000 in
theorem copy_prefix_effect (s : CPU) (initial : s.reg 7#5 = 12#64)
    (d : (copiedRegion (target s) 12).Valid) (r : (copiedRegion (source s) 12).Valid)
    (shares : target s = source s ∨ (copiedRegion (target s) 12).Disjoint (copiedRegion (source s) 12))
    (n : Nat) (fits : n ≤ 12) : CopyEffect s (runCopy s n) n := by
  induction n with
  | zero => exact ⟨rfl, rfl, by simp [runCopy], by simp [runCopy], by simpa using initial, rfl, rfl, rfl⟩
  | succ n ih =>
    have earlier := ih (by omega)
    let mid := runCopy s n
    obtain ⟨mem, src, dst, counter, pc, stack, savedDst, savedSrc⟩ := copy_iteration mid
    have stepCount : n < 12 := by omega
    change CopyEffect s (runDecoded copyLoop mid) (n + 1)
    refine ⟨?_, ?_, ?_, ?_, ?_, stack.trans earlier.stack,
      savedDst.trans earlier.dstSaved, savedSrc.trans earlier.srcSaved⟩
    · rw [mem, earlier.dst, earlier.src, earlier.memory]
      rw [source_word _ _ _ _ _ _ d r shares (Nat.le_refl _) stepCount]
      rfl
    · rw [pc, earlier.pc, if_neg (by omega : n ≠ 12), earlier.count]
      by_cases last : n + 1 = 12
      · simp only [if_pos last, if_pos ((last_word _ stepCount).mpr last)]
      · simp only [if_neg last, if_neg (mt (last_word _ stepCount).mp last)]
    · rw [src, earlier.src, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [dst, earlier.dst, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [counter, earlier.count, BitVec.sub_sub, BitVec.ofNat_add]

end Crypto.BlsG2Affine.RISCV64
