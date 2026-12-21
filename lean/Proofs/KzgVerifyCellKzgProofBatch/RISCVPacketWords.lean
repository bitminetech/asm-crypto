import Proofs.BlsG1Mul.RISCVStandardCopyLoop
import Proofs.HMACSHA256.ARM64Memory

import Proofs.KzgVerifyCellKzgProofBatch.RISCVPacketSource

set_option autoImplicit false
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Packing

def words (power : Bool) : Nat := if power then 36 else 18
variable (power : Bool)
open Crypto.BlsG1Mul.Standard.RISCV64 (copyPrefix copy_pointers copy_pc copy_frame copy_memory roundCopy)
open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.X25519.Invert.RISCV64 (execute)

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

private theorem counter_step (n : Fin (words power)) :
    BitVec.ofNat 64 ((words power) - n.val) - 1#64 = BitVec.ofNat 64 ((words power) - (n.val + 1)) := by
  cases power <;> revert n <;> decide +kernel

private theorem branch_step (n : Fin (words power)) :
    (BitVec.ofNat 64 ((words power) - n.val) - 1#64 != 0#64) = decide (n.val + 1 < (words power)) := by
  cases power <;> revert n <;> decide +kernel

structure CopyPrefixRegisters (s t : CPU) (n : Nat) : Prop where
  source : t.reg 29#5 = s.reg 29#5 + BitVec.ofNat 64 (8*n)
  dest : t.reg 30#5 = s.reg 30#5 + BitVec.ofNat 64 (8*n)
  count : t.reg 7#5 = BitVec.ofNat 64 ((words power)-n)
  frame : ∀ r : Reg, r ≠ 28#5 → r ≠ 29#5 → r ≠ 30#5 → r ≠ 7#5 →
    t.reg r = s.reg r
  pc : t.pc = s.pc + (if n < (words power) then 0#64 else 18#64)

theorem copy_prefix_registers (s : CPU) (count : s.reg 7#5 = BitVec.ofNat 64 (words power))
    (n : Nat) (bound : n ≤ (words power)) : CopyPrefixRegisters power s (copyPrefix s n) n := by
  induction n with
  | zero => exact ⟨by simp [copyPrefix], by simp [copyPrefix], by simpa [copyPrefix] using count,
      fun _ _ _ _ _ => rfl, by cases power <;> simp [copyPrefix, words]⟩
  | succ n ih =>
    let m := copyPrefix s n
    let i : Fin (words power) := ⟨n, by omega⟩
    have p := ih (by omega)
    have q := copy_pointers m
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change (execute roundCopy m).reg 29#5 = _
      rw [q.1, p.source, BitVec.add_assoc, ← BitVec.ofNat_add]
      simp only [Nat.mul_succ]
    · change (execute roundCopy m).reg 30#5 = _
      rw [q.2.1, p.dest, BitVec.add_assoc, ← BitVec.ofNat_add]
      simp only [Nat.mul_succ]
    · change (execute roundCopy m).reg 7#5 = _
      rw [q.2.2, p.count]
      exact counter_step power i
    · intro r a b c d
      exact (copy_frame m r a b c d).trans (p.frame r a b c d)
    · change (execute roundCopy m).pc = _
      rw [copy_pc, p.count, branch_step power i, p.pc]
      have before : n < (words power) := by omega
      simp only [if_pos before, BitVec.add_zero]
      by_cases more : n + 1 < (words power) <;> simp [i, more]

open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside read64_eq_of_cells writeWords_word)
open Crypto.ARM64.Imported (address_delta caller_region_contains_offset caller_outside_delta)
open Crypto.Baseline (Region)

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

def copyDest (s : CPU) : Region := ⟨s.reg 30#5, 8 * words power⟩
def copySource (s : CPU) : Region := ⟨s.reg 29#5, 8 * words power⟩
def copyWord (s : CPU) (i : Nat) := s.mem.read64 (s.reg 29#5 + BitVec.ofNat 64 (8 * i))

theorem copy_separation (s : CPU) (dv : (copyDest power s).Valid)
    (sv : (copySource power s).Valid) (apart : (copyDest power s).Disjoint (copySource power s)) :
    ∀ i < (words power), ∀ j < 8, 8 * words power ≤ ((s.reg 29#5 + BitVec.ofNat 64 (8 * i + j)) - s.reg 30#5).toNat := by
  intro i hi j hj
  have src : (copySource power s).Contains (s.reg 29#5 + BitVec.ofNat 64 (8 * i + j)) := by
    apply caller_region_contains_offset _ sv
    change 8 * i + j < 8 * words power
    omega
  have away : ¬(copyDest power s).Contains (s.reg 29#5 + BitVec.ofNat 64 (8 * i + j)) :=
    fun hit => apart _ ⟨hit, src⟩
  exact caller_outside_delta _ dv _ away

theorem copy_prefix_memory (s : CPU) (count : s.reg 7#5 = BitVec.ofNat 64 (words power))
    (dv : (copyDest power s).Valid) (sv : (copySource power s).Valid)
    (apart : (copyDest power s).Disjoint (copySource power s)) (n : Nat) (bound : n ≤ (words power)) :
    (copyPrefix s n).mem = writeWords s.mem (s.reg 30#5) (copyWord s) n := by
  have separated := copy_separation power s dv sv apart
  induction n with
  | zero => rfl
  | succ n ih =>
    let mid := copyPrefix s n
    have fit : n < (words power) := by omega
    have p := copy_prefix_registers power s count n (by omega)
    have mem := ih (by omega)
    change (execute roundCopy mid).mem = _
    rw [copy_memory, p.dest, p.source, mem]
    change (writeWords _ _ _ n).write64 _ _ = _
    have fresh : (writeWords s.mem (s.reg 30#5) (copyWord s) n).read64
        (s.reg 29#5 + BitVec.ofNat 64 (8 * n)) = copyWord s n := by
      unfold copyWord
      apply read64_eq_of_cells
      intro j
      apply writeWords_outside
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have far := separated n fit j.val j.isLt
      omega
    rw [fresh]
    rfl

#print axioms copy_prefix_registers
#print axioms copy_separation
#print axioms copy_prefix_memory
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Packing
