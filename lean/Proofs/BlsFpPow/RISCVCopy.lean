import Proofs.BlsFpPow.RISCVWrapper
import Proofs.BlsFp12Conjugate.RISCVCopy

namespace Crypto.BlsFpPow.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (Addr CPU)
open Crypto.Poly1305.RISCV64 (scalar)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion source_word)
open Crypto.BlsFp12Conjugate.RISCV64 (source target copy_iteration)

def copyLoop : List Op :=
  [scalar (.load .double 28 29 0) 4, scalar (.store .double 28 30 0) 4,
   scalar (.addi 29 29 8) 2, scalar (.addi 30 30 8) 2, scalar (.addi 7 7 (-1#64)) 2,
   scalar (.branch .ne 7 0 (-14#64)) 4].map .core

def copyOffsets : List Nat := [0, 4, 8, 10, 12, 14]

inductive CopySite where
  | tableOne | tableBase | zeroPower | topDigit | output

def CopySite.offset : CopySite → Nat
  | .tableOne => 78
  | .tableBase => 104
  | .zeroPower => 206
  | .topDigit => 248
  | .output => 376

set_option maxRecDepth 16000 in
theorem CopySite.instructions (site : CopySite) :
    copyOffsets.map (fun off => parse (site.offset + off)) = copyLoop.map some := by cases site <;> decide +kernel

def runCopy (s : CPU) : Nat → CPU
  | 0 => s
  | n + 1 => copyLoop.foldl (fun c op => op.step c) (runCopy s n)

structure Copied (s out : CPU) (count : Nat) : Prop where
  memory : out.mem = copyWords s.mem (target s) (source s) count
  pc : out.pc = if count = 6 then s.pc + 18#64 else s.pc
  source : source out = source s + BitVec.ofNat 64 (8 * count)
  destination : target out = target s + BitVec.ofNat 64 (8 * count)
  remaining : out.reg 7#5 = 6#64 - BitVec.ofNat 64 count
  stack : out.reg 2#5 = s.reg 2#5
  savedOutput : out.reg 9#5 = s.reg 9#5
  savedExponent : out.reg 18#5 = s.reg 18#5

private theorem last_copy : ∀ i : Fin 6,
    (6#64 - BitVec.ofNat 64 i.val = 1#64) ↔ i.val + 1 = 6 := by decide +kernel

set_option maxRecDepth 13000 in
theorem copy_effect (s : CPU) (counter : s.reg 7#5 = 6#64)
    (dst : (copiedRegion (target s) 6).Valid) (src : (copiedRegion (source s) 6).Valid)
    (shares : target s = source s ∨ (copiedRegion (target s) 6).Disjoint (copiedRegion (source s) 6))
    (n : Nat) (fits : n ≤ 6) : Copied s (runCopy s n) n := by
  induction n with
  | zero => exact ⟨rfl, rfl, by simp [runCopy], by simp [runCopy], by simpa using counter, rfl, rfl, rfl⟩
  | succ n ih =>
    have previous := ih (by omega)
    let mid := runCopy s n
    let out := runCopy s (n + 1)
    have iteration : out = Crypto.AES128CTR.RISCV64.runDecoded Crypto.BlsFp12Conjugate.RISCV64.copyLoop mid := rfl
    have facts := copy_iteration mid
    have nextCount : n < 6 := by omega
    rw [← iteration] at facts
    obtain ⟨mem, source, destination, left, pc, stack, outArg, expArg⟩ := facts
    refine ⟨?_, ?_, ?_, ?_, ?_, stack.trans previous.stack, outArg.trans previous.savedOutput,
      expArg.trans previous.savedExponent⟩
    · change out.mem = _
      rw [mem, previous.destination, previous.source, previous.memory]
      rw [source_word _ _ _ _ _ _ dst src shares (Nat.le_refl _) nextCount]
      rfl
    · change out.pc = _
      rw [pc, previous.pc, if_neg (by omega : n ≠ 6), previous.remaining]
      by_cases last : n + 1 = 6
      · simp only [if_pos last, if_pos ((last_copy ⟨n, nextCount⟩).mpr last)]
      · simp only [if_neg last, if_neg (mt (last_copy ⟨n, nextCount⟩).mp last)]
    · change Crypto.BlsFp12Conjugate.RISCV64.source out = _
      rw [source, previous.source, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · change target out = _
      rw [destination, previous.destination, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · change out.reg 7#5 = _
      rw [left, previous.remaining, BitVec.sub_sub, BitVec.ofNat_add]

end Crypto.BlsFpPow.RISCV64
