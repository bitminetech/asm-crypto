import Proofs.ChaCha20.KernelBV
import Proofs.ChaCha20.RISCV64XorLoop

namespace Crypto.ChaCha20.RISCV64

open Crypto.RISCV64 (Addr Reg CPU Instruction)
open Crypto.HMACSHA256.RISCV64 (setPC setPC_reg)

def remainingBytes (s : CPU) : Nat := (s.reg 22#5).toNat

def streamCounter (s : CPU) : UInt32 := UInt32.ofBitVec ((s.reg 19#5).setWidth 32)

def prepareCopy (s : CPU) : CPU :=
  let first := execute (chooseChunk.take 4) s
  let adjusted := if remainingBytes s < 64 then first else execute ((chooseChunk.drop 4).take 1) first
  execute (chooseChunk.drop 5) adjusted

private theorem smallCounter (old : Addr) :
    ((old.setWidth 32 + 1#32).signExtend 64).setWidth 32 =
      old.setWidth 32 + 1#32 := by bv_kernel

private theorem min64_word (x : Addr) :
    (if x.toNat < 64 then x else 64#64) = BitVec.ofNat 64 (min 64 x.toNat) := by
  by_cases less : x.toNat < 64
  · rw [if_pos less, Nat.min_eq_right (by omega), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [if_neg less, Nat.min_eq_left (by omega)]

structure CopySelection (s t : CPU) : Prop where
  mem : t.mem = s.mem
  pc : t.pc = s.pc + 20#64
  counter : streamCounter t = streamCounter s + 1
  source : source t = source s
  target : target t = target s
  stream : scratch t = s.reg 2#5
  chunk : (leftInChunk t).toNat = min 64 (remainingBytes s)
  rest : remainingBytes t = remainingBytes s - min 64 (remainingBytes s)
  keeps : ∀ r, r ≠ 5#5 → r ≠ 6#5 → r ≠ 7#5 → r ≠ 19#5 → r ≠ 22#5 → t.reg r = s.reg r

set_option maxHeartbeats 8500000 in
theorem choice_effect (s : CPU) : CopySelection s (prepareCopy s) := by
  let selection := if remainingBytes s < 64 then s.reg 22#5 else 64#64
  let v := ((s.reg 19#5).setWidth 32 + 1#32).signExtend 64
  have effect : prepareCopy s = setPC
      (((((s.put 19#5 v).put 5#5 64#64).put 6#5 selection).put 22#5 (s.reg 22#5 - selection)).put 7#5
        (s.reg 2#5)) (s.pc + 20#64) := by
    by_cases small : (s.regs[22]).toNat < 64 <;>
      simp (config := { decide := true }) [prepareCopy, chooseChunk, execute, Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
        selection, v, small, xorScalar, xorMove, remainingBytes, setPC, Crypto.RISCV64.CPU.advance,
        Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.reg, Vector.getElem_set, BitVec.add_assoc,
        Crypto.RISCV64.Branch.taken, BitVec.ult]
  rw [effect]
  have seen : selection = BitVec.ofNat 64 (min 64 (remainingBytes s)) := min64_word (s.reg 22#5)
  have size : selection.toNat = min 64 (remainingBytes s) := by
    rw [seen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have safe : selection.toNat ≤ (s.reg 22#5).toNat := by rw [size]; apply Nat.min_le_right
  have left : (s.reg 22#5 - selection).toNat = (s.reg 22#5).toNat - selection.toNat := by
    have hfirst := selection.isLt
    have hlast := (s.reg 22#5).isLt
    rw [BitVec.toNat_sub]
    have e : 2 ^ 64 - selection.toNat + (s.reg 22#5).toNat =
        (s.reg 22#5).toNat - selection.toNat + 2 ^ 64 := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply UInt32.eq_of_toBitVec_eq
    simp (config := { decide := true }) [streamCounter, v, smallCounter]
  · simp (config := { decide := true }) [source]
  · simp (config := { decide := true }) [target]
  · simp (config := { decide := true }) [scratch]
  · simp (config := { decide := true }) [leftInChunk, size]
  · simp only [remainingBytes, setPC_reg, Crypto.RISCV64.reg_put, if_neg (by decide : (22#5 : Reg) ≠ 0),
      if_neg (by decide : (22#5 : Reg) ≠ 7#5), if_pos rfl, if_true, left, size]
  · intro r h5 h6 h7 h19 h22
    by_cases zero : r = 0#5
    · subst r
      rfl
    · change (((((s.put 19#5 v).put 5#5 64#64).put 6#5 selection).put 22#5
          (s.reg 22#5 - selection)).put 7#5 (s.reg 2#5)).reg r = s.reg r
      simp [Crypto.RISCV64.reg_put, zero, h5, h6, h7, h19, h22]

def runChunkCopy (n : Nat) (s : CPU) : CPU :=
  runCopy .byte (n % 8) (runCopy .word (n / 8) s)

structure ChunkCopyEntry (n : Nat) (s : CPU) : Prop where
  amount : (leftInChunk s).toNat = n
  bound : n ≤ 64
  sourceSeparate : ∀ i < n, ∀ j < n, atByte (source s) i ≠ atByte (target s) j
  streamSeparate : ∀ i < n, ∀ j < n, atByte (scratch s) i ≠ atByte (target s) j

private theorem separate_distance (p b : Addr) (n : Nat) (no : ∀ j < n, p ≠ atByte b j) :
    n ≤ (p - b).toNat := by
  by_contra! small
  exact no _ small (Crypto.ARM64.Imported.address_reconstruct b p).symm

theorem chunk_copy (n : Nat) (s : CPU) (entry : ChunkCopyEntry n s) :
    let out := runChunkCopy n s
    XorWrites (source s) (scratch s) (target s) n s.mem out.mem ∧
    source out = atByte (source s) n ∧ target out = atByte (target s) n ∧
    out.pc = s.pc - 36#64 ∧
    (∀ r, r ≠ 5#5 → r ≠ 6#5 → r ≠ 7#5 → r ≠ 20#5 → r ≠ 21#5 → r ≠ 28#5 → r ≠ 29#5 →
      out.reg r = s.reg r) := by
  let middle := runCopy .word (n / 8) s
  have length : 8 * (n / 8) + n % 8 = n := by omega
  have words : CopyEntry .word (n / 8) (n % 8) s := by
    refine ⟨?_, by simp [CopyWidth.bytes]; omega, ?_, ?_⟩
    · simpa only [CopyWidth.bytes, length] using entry.amount
    · intro i hi j hj
      apply entry.sourceSeparate <;> simp [CopyWidth.bytes] at hi hj <;> omega
    · intro i hi j hj
      apply entry.streamSeparate <;> simp [CopyWidth.bytes] at hi hj <;> omega
  have wordRun : CopyResult .word (n / 8) (n % 8) s middle := copy_loop _ _ _ s words
  have bytes : CopyEntry .byte (n % 8) 0 middle := by
    refine ⟨?_, by decide, ?_, ?_⟩
    · simpa only [CopyWidth.bytes, Nat.one_mul, Nat.add_zero] using wordRun.rest
    · intro i hi j hj
      rw [wordRun.nextSource, wordRun.nextTarget, atByte_add, atByte_add]
      apply entry.sourceSeparate <;> simp [CopyWidth.bytes] at * <;> omega
    · intro i hi j hj
      rw [wordRun.nextScratch, wordRun.nextTarget, atByte_add, atByte_add]
      apply entry.streamSeparate <;> simp [CopyWidth.bytes] at * <;> omega
  have byteRun := copy_loop .byte (n % 8) 0 middle bytes
  have tail := byteRun.writes
  rw [wordRun.nextSource, wordRun.nextTarget, wordRun.nextScratch] at tail
  have joined := wordRun.writes.append tail
    (by simp only [CopyWidth.bytes, Nat.one_mul, length]; have := entry.bound; omega)
    (fun i hi => separate_distance _ _ _ fun j hj => entry.sourceSeparate _
      (by simp [CopyWidth.bytes] at *; omega) _ (by simp [CopyWidth.bytes] at *; omega))
    (fun i hi => separate_distance _ _ _ fun j hj => entry.streamSeparate _
      (by simp [CopyWidth.bytes] at *; omega) _ (by simp [CopyWidth.bytes] at *; omega))
  unfold runChunkCopy
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [CopyWidth.bytes, Nat.one_mul, length] using joined
  · rw [byteRun.nextSource, wordRun.nextSource, atByte_add]
    simp only [CopyWidth.bytes, Nat.one_mul, length]
  · rw [byteRun.nextTarget, wordRun.nextTarget, atByte_add]
    simp only [CopyWidth.bytes, Nat.one_mul, length]
  · rw [byteRun.pc, wordRun.pc]
    simp [CopyWidth.exitDistance, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  · intro r n5 n6 n7 n20 n21 n28 n29
    exact (byteRun.preserves r n5 n6 n7 n20 n21 n28 n29).trans
      (wordRun.preserves r n5 n6 n7 n20 n21 n28 n29)

end Crypto.ChaCha20.RISCV64
