import Proofs.AES128CTR.ARM64XorLoop

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded address_reconstruct)
open Crypto.ChaCha20 (XorWrites atByte atByte_add)
open Crypto.ChaCha20.ARM64 (CopyWidth)

def copyCount (s : Arm64.State) : Nat := (s.readReg64 .x9).toNat

structure CtrChunkAccess (s : Arm64.State) : Prop where
  bounded : copyCount s ≤ 64
  words : CtrCopyAccess .word (copyCount s / 8) s
  byteRead : ∀ i < copyCount s, s.mem.canRead (atByte (copySource s) i) 1 = true
  byteStream : ∀ i < copyCount s, s.mem.canRead (atByte (copyStream s) i) 1 = true
  byteWrite : ∀ i < copyCount s, s.mem.canWrite (atByte (copyTarget s) i) 1 = true
  separateSource : ∀ i < copyCount s, ∀ j < copyCount s, atByte (copySource s) i ≠ atByte (copyTarget s) j
  separateStream : ∀ i < copyCount s, ∀ j < copyCount s, atByte (copyStream s) i ≠ atByte (copyTarget s) j

def copyChunkWords (s : Arm64.State) : Arm64.State := runCopy .word (copyCount s / 8) s
def copyChunkRemainder (s : Arm64.State) : Arm64.State := runDecoded (copyGuard .word) (copyChunkWords s)
def copyChunkBytes (s : Arm64.State) : Arm64.State := runCopy .byte (copyCount s % 8) (copyChunkRemainder s)
def runCopyChunk (s : Arm64.State) : Arm64.State := runDecoded (copyGuard .byte) (copyChunkBytes s)

private theorem outside (p q : BitVec 64) (n : Nat) (separate : ∀ j < n, p ≠ atByte q j) :
    n ≤ (p - q).toNat := by
  by_contra! overlap
  exact separate _ overlap (address_reconstruct q p).symm

theorem copy_chunk_remainder_access (s : Arm64.State) (access : CtrChunkAccess s) :
    CtrCopyAccess .byte (copyCount s % 8) (copyChunkRemainder s) ∧
      copyCount (copyChunkRemainder s) = copyCount s % 8 := by
  let words := copyChunkWords s
  let rest := copyChunkRemainder s
  let wordCount := 8 * (copyCount s / 8)
  let remainder := copyCount s % 8
  have chunks : wordCount + remainder = copyCount s := by
    dsimp [wordCount, remainder]
    omega
  obtain ⟨_, src, ks, dst, left, _, _, _, _, readable, writable, _⟩ :=
    copy_loop_effect .word (copyCount s / 8) s access.words
  change ∀ p k, words.mem.canWrite p k = s.mem.canWrite p k at writable
  obtain ⟨restMem, restRegs, _, _, _⟩ := copy_guard_effect .word words
  change rest.mem = words.mem at restMem
  change rest.regs = words.regs at restRegs
  have restSrc : copySource rest = atByte (copySource s) wordCount := by
    change copySource words = _ at src
    simpa only [copySource, Arm64.State.readReg64, restRegs] using src
  have restKs : copyStream rest = atByte (copyStream s) wordCount := by
    change copyStream words = _ at ks
    simpa only [copyStream, Arm64.State.readReg64, restRegs] using ks
  have restDst : copyTarget rest = atByte (copyTarget s) wordCount := by
    change copyTarget words = _ at dst
    simpa only [copyTarget, Arm64.State.readReg64, restRegs] using dst
  have stillCount : copyCount words = remainder := by
    change copyCount words = copyCount s - wordCount at left
    omega
  have restCount : copyCount rest = remainder := by
    simpa only [copyCount, Arm64.State.readReg64, restRegs] using stillCount
  have bytesAccess : CtrCopyAccess .byte remainder rest := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change 1 * remainder ≤ copyCount rest
      simp [restCount]
    · intro i hi
      change rest.mem.canRead (atByte (copySource rest) (1 * i)) 1 = true
      rw [Nat.one_mul, restSrc, atByte_add, restMem]
      exact readable _ _ (access.byteRead _ (by omega))
    · intro i hi
      change rest.mem.canRead (atByte (copyStream rest) (1 * i)) 1 = true
      rw [Nat.one_mul, restKs, atByte_add, restMem]
      exact readable _ _ (access.byteStream _ (by omega))
    · intro i hi
      change rest.mem.canWrite (atByte (copyTarget rest) (1 * i)) 1 = true
      rw [Nat.one_mul, restDst, atByte_add, restMem, writable]
      exact access.byteWrite _ (by omega)
    · intro i hi j hj
      rw [restSrc, restDst, atByte_add, atByte_add]
      exact access.separateSource _ (by change i < 1 * remainder at hi; omega) _
        (by change j < 1 * remainder at hj; omega)
    · intro i hi j hj
      rw [restKs, restDst, atByte_add, atByte_add]
      exact access.separateStream _ (by change i < 1 * remainder at hi; omega) _
        (by change j < 1 * remainder at hj; omega)
  exact ⟨bytesAccess, restCount⟩

set_option maxRecDepth 4096 in
theorem copy_chunk_effect (s : Arm64.State) (access : CtrChunkAccess s) :
    let out := runCopyChunk s
    XorWrites (copySource s) (copyStream s) (copyTarget s) (copyCount s) s.mem out.mem ∧
      copySource out = atByte (copySource s) (copyCount s) ∧
      copyStream out = atByte (copyStream s) (copyCount s) ∧
      copyTarget out = atByte (copyTarget s) (copyCount s) ∧
      copyCount out = 0 ∧ out.readReg64 .x22 = s.readReg64 .x22 ∧
      out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc - 92#64 ∧ CopyRegisters s out := by
  let words := copyChunkWords s
  let rest := copyChunkRemainder s
  let wordCount := 8 * (copyCount s / 8)
  let remainder := copyCount s % 8
  have chunks : wordCount + remainder = copyCount s := by
    dsimp [wordCount, remainder]
    omega
  have small : remainder < 8 := Nat.mod_lt _ (by decide)
  obtain ⟨written, src, ks, dst, left, remaining, sp, live, pc, readable, writable, wordFrame⟩ :=
    copy_loop_effect .word (copyCount s / 8) s access.words
  change XorWrites (copySource s) (copyStream s) (copyTarget s) wordCount s.mem words.mem at written
  change ∀ p k, words.mem.canWrite p k = s.mem.canWrite p k at writable
  obtain ⟨restMem, restRegs, restSP, restLive, restPC⟩ := copy_guard_effect .word words
  change rest.mem = words.mem at restMem
  change rest.regs = words.regs at restRegs
  have restSrc : copySource rest = atByte (copySource s) wordCount := by
    change copySource words = _ at src
    simpa only [copySource, Arm64.State.readReg64, restRegs] using src
  have restKs : copyStream rest = atByte (copyStream s) wordCount := by
    change copyStream words = _ at ks
    simpa only [copyStream, Arm64.State.readReg64, restRegs] using ks
  have restDst : copyTarget rest = atByte (copyTarget s) wordCount := by
    change copyTarget words = _ at dst
    simpa only [copyTarget, Arm64.State.readReg64, restRegs] using dst
  have stillCount : copyCount words = remainder := by
    change copyCount words = copyCount s - wordCount at left
    omega
  have restCount : copyCount rest = remainder := by
    simpa only [copyCount, Arm64.State.readReg64, restRegs] using stillCount
  have restRemaining : rest.readReg64 .x22 = s.readReg64 .x22 := by
    change words.readReg64 .x22 = _ at remaining
    simpa only [Arm64.State.readReg64, restRegs] using remaining
  have restPC' : rest.pc = s.pc + 32#64 := by
    change rest.pc = words.pc + (if copyCount words < 8 then 32#64 else 8#64) at restPC
    change words.pc = _ at pc
    rw [restPC, stillCount, if_pos small, pc]
  obtain ⟨bytesAccess, _⟩ := copy_chunk_remainder_access s access
  let bytes := copyChunkBytes s
  obtain ⟨finished, outSrc, outKs, outDst, outCount, outRemaining, outSP, outLive, outPC, _, _, byteFrame⟩ :=
    copy_loop_effect .byte remainder rest bytesAccess
  have exhausted : copyCount bytes = 0 := by
    change copyCount bytes = copyCount rest - 1 * remainder at outCount
    simp [restCount] at outCount
    exact outCount
  obtain ⟨endMem, endRegs, endSP, endLive, endPC⟩ := copy_guard_effect .byte bytes
  change (runCopyChunk s).mem = bytes.mem at endMem
  change (runCopyChunk s).regs = bytes.regs at endRegs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, endSP.trans (outSP.trans (restSP.trans sp)),
    endLive.trans (outLive.trans (restLive.trans live)), ?_,
    wordFrame.trans ((CopyRegisters.of_regs restRegs).trans (byteFrame.trans (CopyRegisters.of_regs endRegs)))⟩
  · change XorWrites _ _ _ _ _ (runCopyChunk s).mem
    rw [endMem]
    change XorWrites (copySource rest) (copyStream rest) (copyTarget rest) (1 * remainder) rest.mem bytes.mem at finished
    rw [Nat.one_mul, restSrc, restKs, restDst, restMem] at finished
    have bound := access.bounded
    rw [← chunks]
    exact written.append finished (by omega) (fun i hi => outside _ _ _ fun j hj =>
      access.separateSource _ (by omega) _ (by omega)) (fun i hi => outside _ _ _ fun j hj =>
      access.separateStream _ (by omega) _ (by omega))
  · change copySource bytes = atByte (copySource rest) (1 * remainder) at outSrc
    rw [Nat.one_mul, restSrc, atByte_add, chunks] at outSrc
    simpa only [copySource, Arm64.State.readReg64, endRegs] using outSrc
  · change copyStream bytes = atByte (copyStream rest) (1 * remainder) at outKs
    rw [Nat.one_mul, restKs, atByte_add, chunks] at outKs
    simpa only [copyStream, Arm64.State.readReg64, endRegs] using outKs
  · change copyTarget bytes = atByte (copyTarget rest) (1 * remainder) at outDst
    rw [Nat.one_mul, restDst, atByte_add, chunks] at outDst
    simpa only [copyTarget, Arm64.State.readReg64, endRegs] using outDst
  · simpa only [copyCount, Arm64.State.readReg64, endRegs] using exhausted
  · simpa only [Arm64.State.readReg64, endRegs] using outRemaining.trans restRemaining
  · change (runCopyChunk s).pc = _
    change (runCopyChunk s).pc = bytes.pc + (if copyCount bytes < 1 then -124#64 else 4#64) at endPC
    change bytes.pc = rest.pc at outPC
    rw [endPC, exhausted, if_pos (by decide : 0 < 1), outPC, restPC']
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]

end Crypto.AES128CTR.ARM64
