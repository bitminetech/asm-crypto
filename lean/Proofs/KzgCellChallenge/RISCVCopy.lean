import Proofs.KzgCellChallenge.RISCVCode
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.Kzg.CellChallenge.RISCV64

open Crypto.RISCV64
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside read64_eq_of_cells)

def copyBlock : List Instruction := [
  ⟨.load .double 5 14 0, 4⟩, ⟨.store .double 5 22 0, 4⟩,
  ⟨.addi 14 14 8, 2⟩, ⟨.addi 22 22 8, 2⟩,
  ⟨.addi 15 15 (-8#64), 2⟩, ⟨.branch .ne 15 0 (-14#64), 2⟩]

def liftInstruction (ins : Instruction) : Crypto.Poly1305.RISCV64.Op :=
  .core (.core (.scalar ins))

def copyStarts : List Nat := [282, 476, 510]

theorem exact_copy_blocks (image : Image) (start : Nat) (member : start ∈ copyStarts) :
    ([start, start + 4, start + 8, start + 10, start + 12, start + 14].mapM
      (Crypto.Poly1305.RISCV64.decodeAt image.chunks)) = some (copyBlock.map liftInstruction) := by
  simp only [copyStarts, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl <;> cases image <;> decide +kernel

def stepCopy (s : CPU) : CPU :=
  let word := s.mem.read64 (s.reg 14#5)
  let count := s.reg 15#5 - 8#64
  let out := ((s.put 5#5 word).put 14#5 (s.reg 14#5 + 8)).put 22#5 (s.reg 22#5 + 8)
  let out := (out.put 15#5 count).write (s.mem.write64 (s.reg 22#5) word)
  { out with pc := s.pc + if count = 0#64 then 16 else 0 }

set_option maxRecDepth 8192 in
theorem copy_block_effect (s : CPU) : run copyBlock s = stepCopy s := by
  have subEq (x : BitVec 64) : x + 18446744073709551608#64 = x - 8#64 := by bv_omega
  by_cases last : s.reg 15#5 - 8#64 = 0#64
  all_goals
    simp (config := {decide := true}) [run, copyBlock, stepCopy, Instruction.step, Branch.taken,
      Width.load, Width.store, subEq, BitVec.add_assoc, last]
  all_goals
    simp [CPU.advance, CPU.write, CPU.put, BitVec.add_assoc]

@[local simp] private theorem reg_with_pc (s : CPU) (pc : Addr) (r : Reg) :
    ({s with pc := pc} : CPU).reg r = s.reg r := rfl

def copies (s : CPU) : Nat → CPU
  | 0 => s
  | n + 1 => run copyBlock (copies s n)

structure CopyPrefix (start out : CPU) (words done : Nat) : Prop where
  pc : out.pc = start.pc + if done = words then 16 else 0
  memory : out.mem = writeWords start.mem (start.reg 22#5)
    (fun j => start.mem.read64 (start.reg 14#5 + BitVec.ofNat 64 (8 * j))) done
  source : out.reg 14#5 = start.reg 14#5 + BitVec.ofNat 64 (8 * done)
  dest : out.reg 22#5 = start.reg 22#5 + BitVec.ofNat 64 (8 * done)
  count : out.reg 15#5 = BitVec.ofNat 64 (8 * (words - done))
  preserved : ∀ r, r ≠ 5#5 → r ≠ 22#5 → r ≠ 14#5 → r ≠ 15#5 → out.reg r = start.reg r

set_option maxRecDepth 8192 in
theorem copy_prefix (s : CPU) (words done : Nat)
    (positive : 0 < words) (bounded : 8 * words < 2 ^ 64) (fits : done ≤ words)
    (count : s.reg 15#5 = BitVec.ofNat 64 (8 * words))
    (apart : ∀ i < 8 * words, 8 * words ≤ (s.reg 14#5 + BitVec.ofNat 64 i - s.reg 22#5).toNat) :
    CopyPrefix s (copies s done) words done := by
  induction done with
  | zero =>
    refine ⟨?_, rfl, by simp [copies], by simp [copies], by simpa [copies] using count, fun _ _ _ _ _ => rfl⟩
    simp [copies, show (0 : Nat) ≠ words by omega]
  | succ done ih =>
    have prev := ih (by omega)
    let t := copies s done
    have src : t.mem.read64 (t.reg 14#5) = s.mem.read64 (s.reg 14#5 + BitVec.ofNat 64 (8 * done)) := by
      rw [prev.source]
      apply read64_eq_of_cells
      intro q
      rw [prev.memory, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply writeWords_outside
      exact Nat.le_trans (by omega) (apart _ (by have := q.isLt; omega))
    have nextSrc : (stepCopy t).reg 14#5 = t.reg 14#5 + 8#64 := by
      simp only [stepCopy, reg_with_pc, reg_write]
      simp (config := {decide := true})
    have nextDst : (stepCopy t).reg 22#5 = t.reg 22#5 + 8#64 := by
      simp only [stepCopy, reg_with_pc, reg_write]
      simp (config := {decide := true})
    have nextCount : (stepCopy t).reg 15#5 = t.reg 15#5 - 8#64 := by
      simp only [stepCopy, reg_with_pc, reg_write]
      simp (config := {decide := true})
    have countEq : 8 * (words - done) = 8 * (words - (done + 1)) + 8 := by omega
    have countStep : t.reg 15#5 - 8#64 = BitVec.ofNat 64 (8 * (words - (done + 1))) := by
      rw [prev.count, countEq, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have exit : t.reg 15#5 - 8#64 = 0#64 ↔ done + 1 = words := by
      rw [countStep]
      constructor
      · intro nz
        have eq := congrArg BitVec.toNat nz
        change (BitVec.ofNat 64 (8 * (words - (done + 1)))).toNat = 0 at eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at eq
        omega
      · intro endCount
        rw [endCount, Nat.sub_self, Nat.mul_zero]
    change CopyPrefix s (run copyBlock t) words (done + 1)
    rw [copy_block_effect]
    refine ⟨?_, ?_, ?_, ?_, nextCount.trans countStep, ?_⟩
    · change (t.pc + if t.reg 15#5 - 8#64 = 0#64 then 16 else 0) = _
      rw [prev.pc, if_neg (show done ≠ words by omega)]
      simp [exit]
    · change t.mem.write64 (t.reg 22#5) (t.mem.read64 (t.reg 14#5)) = _
      rw [src, prev.dest, prev.memory]
      rfl
    · rw [nextSrc, prev.source]
      simp [Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [nextDst, prev.dest]
      simp [Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · intro r q1 q2 q3 q4
      show (stepCopy t).reg r = s.reg r
      simp only [stepCopy, reg_with_pc, reg_write]
      rw [reg_put]
      by_cases zero : r = 0
      · subst r; exact (reg_zero _).symm
      · rw [if_neg zero, if_neg q4, reg_put, if_neg zero, if_neg q2,
          reg_put, if_neg zero, if_neg q3, reg_put, if_neg zero, if_neg q1]
        exact prev.preserved r q1 q2 q3 q4

end Crypto.Kzg.CellChallenge.RISCV64
