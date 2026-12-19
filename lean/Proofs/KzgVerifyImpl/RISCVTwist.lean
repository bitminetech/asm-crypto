import Proofs.BlsG1Mul.RISCVStandardCopyLoop
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.Kzg.VerifyImpl.RISCV64.Twist
open Crypto.BlsG1Mul.Standard.RISCV64 (copyPrefix copy_pointers copy_pc copy_frame copy_memory roundCopy)
open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.X25519.Invert.RISCV64 (execute)

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

private theorem counter_step (n : Fin 24) :
    BitVec.ofNat 64 (24 - n.val) - 1#64 = BitVec.ofNat 64 (24 - (n.val + 1)) := by
  revert n
  decide +kernel

private theorem branch_step (n : Fin 24) :
    (BitVec.ofNat 64 (24 - n.val) - 1#64 != 0#64) = decide (n.val + 1 < 24) := by
  revert n
  decide +kernel

structure CopyPrefixRegisters (s t : CPU) (n : Nat) : Prop where
  source : t.reg 29#5 = s.reg 29#5 + BitVec.ofNat 64 (8*n)
  dest : t.reg 30#5 = s.reg 30#5 + BitVec.ofNat 64 (8*n)
  count : t.reg 7#5 = BitVec.ofNat 64 (24-n)
  frame : ∀ r : Reg, r ≠ 28#5 → r ≠ 29#5 → r ≠ 30#5 → r ≠ 7#5 →
    t.reg r = s.reg r
  pc : t.pc = s.pc + (if n < 24 then 0#64 else 18#64)

theorem copy_prefix_registers (s : CPU) (count : s.reg 7#5 = 24#64)
    (n : Nat) (bound : n ≤ 24) : CopyPrefixRegisters s (copyPrefix s n) n := by
  induction n with
  | zero => exact ⟨by simp [copyPrefix], by simp [copyPrefix], by simpa [copyPrefix] using count,
      fun _ _ _ _ _ => rfl, by simp [copyPrefix]⟩
  | succ n ih =>
    let m := copyPrefix s n
    let i : Fin 24 := ⟨n, by omega⟩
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
      exact counter_step i
    · intro r a b c d
      exact (copy_frame m r a b c d).trans (p.frame r a b c d)
    · change (execute roundCopy m).pc = _
      rw [copy_pc, p.count, branch_step i, p.pc]
      have before : n < 24 := by omega
      simp only [if_pos before, BitVec.add_zero]
      by_cases more : n + 1 < 24 <;> simp [i, more]

open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside read64_eq_of_cells writeWords_word)
open Crypto.ARM64.Imported (address_delta caller_region_contains_offset caller_outside_delta)
open Crypto.Baseline (Region)

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

def copyDest (s : CPU) : Region := ⟨s.reg 30#5, 192⟩
def copySource (s : CPU) : Region := ⟨s.reg 29#5, 192⟩
def copyWord (s : CPU) (i : Nat) := s.mem.read64 (s.reg 29#5 + BitVec.ofNat 64 (8 * i))

theorem copy_separation (s : CPU) (dv : (copyDest s).Valid)
    (sv : (copySource s).Valid) (apart : (copyDest s).Disjoint (copySource s)) :
    ∀ i < 24, ∀ j < 8, 192 ≤ ((s.reg 29#5 + BitVec.ofNat 64 (8 * i + j)) - s.reg 30#5).toNat := by
  intro i hi j hj
  have src : (copySource s).Contains (s.reg 29#5 + BitVec.ofNat 64 (8 * i + j)) := by
    apply caller_region_contains_offset _ sv
    change 8 * i + j < 192
    omega
  have away : ¬(copyDest s).Contains (s.reg 29#5 + BitVec.ofNat 64 (8 * i + j)) :=
    fun hit => apart _ ⟨hit, src⟩
  exact caller_outside_delta _ dv _ away

theorem copy_prefix_memory (s : CPU) (count : s.reg 7#5 = 24#64)
    (dv : (copyDest s).Valid) (sv : (copySource s).Valid)
    (apart : (copyDest s).Disjoint (copySource s)) (n : Nat) (bound : n ≤ 24) :
    (copyPrefix s n).mem = writeWords s.mem (s.reg 30#5) (copyWord s) n := by
  have separated := copy_separation s dv sv apart
  induction n with
  | zero => rfl
  | succ n ih =>
    let mid := copyPrefix s n
    have fit : n < 24 := by omega
    have p := copy_prefix_registers s count n (by omega)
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

theorem copy_word (s : CPU) (count : s.reg 7#5 = 24#64)
    (dv : (copyDest s).Valid) (sv : (copySource s).Valid)
    (apart : (copyDest s).Disjoint (copySource s)) (i : Fin 24) :
    (copyPrefix s 24).mem.read64 (s.reg 30#5 + BitVec.ofNat 64 (8 * i.val)) =
      s.mem.read64 (s.reg 29#5 + BitVec.ofNat 64 (8 * i.val)) := by
  rw [copy_prefix_memory s count dv sv apart 24 (by decide)]
  exact writeWords_word s.mem _ (copyWord s) 24 i.val i.isLt (by decide)

#print axioms copy_prefix_registers
#print axioms copy_separation
#print axioms copy_prefix_memory
#print axioms copy_word

end Crypto.Kzg.VerifyImpl.RISCV64.Twist
