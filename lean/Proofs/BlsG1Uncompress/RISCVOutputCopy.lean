import Proofs.BlsG1Uncompress.RISCVFiniteInput
import Proofs.BlsG1Uncompress.OutputBytes

namespace Crypto.BlsG1Uncompress.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.AES128CTR.RISCV64 (Op runDecoded)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsFp6Mul.RISCV64 (move)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion source_word)
open Crypto.BlsFp12Conjugate.RISCV64 (source target runCopy copyLoop copy_iteration)

def outputSetup : List Op := [move 29 2, move 30 18, insn (.addi 7 0 18) 2]
def outputCopy : List Op := outputSetup ++ copyLoop

theorem output_copy_code : outputCopy <:+: code := by decide +kernel

structure CopyEffect (s out : CPU) (n : Nat) : Prop where
  memory : out.mem = copyWords s.mem (target s) (source s) n
  pc : out.pc = (if n = 18 then s.pc + 18#64 else s.pc)
  src : source out = source s + BitVec.ofNat 64 (8 * n)
  dst : target out = target s + BitVec.ofNat 64 (8 * n)
  count : out.reg 7#5 = 18#64 - BitVec.ofNat 64 n
  stack : out.reg 2#5 = s.reg 2#5
  dstSaved : out.reg 9#5 = s.reg 9#5
  srcSaved : out.reg 18#5 = s.reg 18#5

private theorem last_word (n : Nat) (fit : n < 18) :
    (18#64 - BitVec.ofNat 64 n = 1#64) ↔ n + 1 = 18 := by
  constructor
  · intro h
    have word : 18#64 = BitVec.ofNat 64 (n + 1) := by
      rw [BitVec.ofNat_add]
      have restore := BitVec.sub_add_cancel (18#64) (BitVec.ofNat 64 n)
      rw [h, BitVec.add_comm] at restore
      exact restore.symm
    have values := congrArg BitVec.toNat word
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n + 1 < 2 ^ 64)] at values
    omega
  · intro h
    have : n = 17 := by omega
    subst n
    decide

set_option maxRecDepth 10000 in
theorem copy_prefix (s : CPU) (initial : s.reg 7#5 = 18#64)
    (d : (copiedRegion (target s) 18).Valid) (r : (copiedRegion (source s) 18).Valid)
    (shares : target s = source s ∨ (copiedRegion (target s) 18).Disjoint (copiedRegion (source s) 18))
    (n : Nat) (fits : n ≤ 18) : CopyEffect s (runCopy s n) n := by
  induction n with
  | zero => exact ⟨rfl, rfl, by simp [runCopy], by simp [runCopy], by simpa using initial, rfl, rfl, rfl⟩
  | succ n ih =>
    have earlier := ih (by omega)
    let mid := runCopy s n
    obtain ⟨mem, src, dst, counter, pc, stack, savedDst, savedSrc⟩ := copy_iteration mid
    have stepCount : n < 18 := by omega
    change CopyEffect s (runDecoded copyLoop mid) (n + 1)
    refine ⟨?_, ?_, ?_, ?_, ?_, stack.trans earlier.stack,
      savedDst.trans earlier.dstSaved, savedSrc.trans earlier.srcSaved⟩
    · rw [mem, earlier.dst, earlier.src, earlier.memory]
      rw [source_word _ _ _ _ _ _ d r shares (Nat.le_refl _) stepCount]
      rfl
    · rw [pc, earlier.pc, if_neg (by omega : n ≠ 18), earlier.count]
      by_cases last : n + 1 = 18
      · simp only [if_pos last, if_pos ((last_word _ stepCount).mpr last)]
      · simp only [if_neg last, if_neg (mt (last_word _ stepCount).mp last)]
    · rw [src, earlier.src, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [dst, earlier.dst, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [counter, earlier.count, BitVec.sub_sub, BitVec.ofNat_add]

set_option maxRecDepth 15000 in
theorem output_setup_effect (s : CPU) :
    let t := execute outputSetup s
    t.reg 29#5 = s.reg 2#5 ∧ t.reg 30#5 = s.reg 18#5 ∧ t.reg 7#5 = 18#64 ∧
      t.reg 2#5 = s.reg 2#5 ∧ t.mem = s.mem := by
  simp (config := {decide := true}) [outputSetup, execute, insn, move,
    Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, Crypto.RISCV64.pc_advance]
  exact Crypto.RISCV64.reg_zero s

set_option maxHeartbeats 3000000 in
theorem copied_output (s : CPU)
    (sourceValid : (copiedRegion (s.reg 2#5) 18).Valid)
    (destValid : (copiedRegion (s.reg 18#5) 18).Valid)
    (separate : (copiedRegion (s.reg 18#5) 18).Disjoint (copiedRegion (s.reg 2#5) 18)) :
    let t := execute outputSetup s
    (runCopy t 18).mem = copyWords s.mem (s.reg 18#5) (s.reg 2#5) 18 ∧
      (runCopy t 18).reg 2#5 = s.reg 2#5 := by
  let t := execute outputSetup s
  obtain ⟨src, dst, count, stack, mem⟩ := output_setup_effect s
  change t.reg 29#5 = s.reg 2#5 at src
  change t.reg 30#5 = s.reg 18#5 at dst
  change t.reg 7#5 = 18#64 at count
  change t.reg 2#5 = s.reg 2#5 at stack
  change t.mem = s.mem at mem
  have facts := copy_prefix t count (by simpa [target, dst] using destValid)
    (by simpa [source, src] using sourceValid)
    (Or.inr (by simpa [target, source, dst, src] using separate)) 18 (by decide)
  refine ⟨?_, facts.stack.trans stack⟩
  simpa [target, source, dst, src, mem] using facts.memory

theorem output_coordinate (s : CPU)
    (sourceValid : (copiedRegion (s.reg 2#5) 18).Valid)
    (destValid : (copiedRegion (s.reg 18#5) 18).Valid)
    (separate : (copiedRegion (s.reg 18#5) 18).Disjoint (copiedRegion (s.reg 2#5) 18))
    (coordinate : Fin 3) :
    (Crypto.BlsFpNeg.ARM64.readWords (runCopy (execute outputSetup s) 18).mem
      (s.reg 18#5 + BitVec.ofNat 64 (48 * coordinate.val))).bytes =
    (Crypto.BlsFpNeg.ARM64.readWords s.mem
      (s.reg 2#5 + BitVec.ofNat 64 (48 * coordinate.val))).bytes := by
  rw [(copied_output s sourceValid destValid separate).1]
  exact congrArg Crypto.BlsFpNeg.Words.bytes (Crypto.BlsG1Uncompress.copied_coordinates _ _ _ coordinate)

theorem output_outside (s : CPU)
    (sourceValid : (copiedRegion (s.reg 2#5) 18).Valid)
    (destValid : (copiedRegion (s.reg 18#5) 18).Valid)
    (separate : (copiedRegion (s.reg 18#5) 18).Disjoint (copiedRegion (s.reg 2#5) 18))
    (p : BitVec 64) (outside : ¬(copiedRegion (s.reg 18#5) 18).Contains p) :
    (runCopy (execute outputSetup s) 18).mem.cells p = s.mem.cells p := by
  rw [(copied_output s sourceValid destValid separate).1]
  exact Crypto.BlsFp12Conjugate.copied_outside _ _ _ _ destValid p outside

end Crypto.BlsG1Uncompress.RISCV64
