import Proofs.KzgFrInverse.RISCVCopy
import Proofs.KzgFrInverse.RISCVScan
import Proofs.BlsG1Neg.CopyMemory

namespace Crypto.Kzg.FrInverse.RISCV64

open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.BlsG1Neg (copyRegion copiedMemory copied_words_memory)
open Crypto.HMACSHA256.ARM64 (writeWords)

def copyIterations : Nat → CPU → CPU
  | 0, s => s
  | n + 1, s => copyIterations n (run copyLoop s)

theorem copy_step_cursors (s : CPU) :
    (copiedStep s).reg 29#5 = s.reg 29#5 + 8#64 ∧ (copiedStep s).reg 30#5 = s.reg 30#5 + 8#64 ∧
      (copiedStep s).reg 7#5 = s.reg 7#5 - 1#64 := by
  simp (config := {decide := true}) [copiedStep, CPU.reg, CPU.put]

private theorem copy_step_keeps (s : CPU) (r : Reg)
    (value : r ≠ 28#5) (source : r ≠ 29#5) (target : r ≠ 30#5) (count : r ≠ 7#5) :
    (copiedStep s).reg r = s.reg r := by
  change ((((s.put 28#5 _).put 29#5 _).put 30#5 _).put 7#5 _).reg r = _
  simp only [Crypto.RISCV64.reg_put, if_neg value, if_neg source, if_neg target, if_neg count]
  by_cases zero : r = 0#5
  · subst r
    exact (Crypto.RISCV64.reg_zero s).symm
  · simp [zero, CPU.reg]

theorem copy_iterations_keep (n : Nat) (s : CPU) (r : Reg)
    (value : r ≠ 28#5) (source : r ≠ 29#5) (target : r ≠ 30#5) (count : r ≠ 7#5) :
    (copyIterations n s).reg r = s.reg r := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    change (copyIterations n (run copyLoop s)).reg r = _
    rw [ih, copy_effect]
    exact copy_step_keeps s r value source target count

theorem copy_sequence_memory (n : Nat) (s : CPU) :
    (copyIterations n s).mem = copiedMemory n s.mem (s.reg 29#5) (s.reg 30#5) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    change (copyIterations n (run copyLoop s)).mem = _
    rw [copy_effect, ih, (copy_step_cursors s).1, (copy_step_cursors s).2.1]
    rfl

theorem copy_at_addresses (n : Nat) (s : CPU) (source : (copyRegion (s.reg 29#5) n).Valid)
    (destination : (copyRegion (s.reg 30#5) n).Valid)
    (separate : (copyRegion (s.reg 29#5) n).Disjoint (copyRegion (s.reg 30#5) n)) :
    (copyIterations n s).mem = writeWords s.mem (s.reg 30#5)
      (fun i => s.mem.read64 (s.reg 29#5 + BitVec.ofNat 64 (8 * i))) n := by
  rw [copy_sequence_memory]
  exact copied_words_memory _ _ _ _ source destination separate

def copyAddressAfter (s : CPU) : Addr :=
  if s.reg 7#5 = 1#64 then s.pc + 18#64 else s.pc

private theorem copy_pc (s : CPU) : (run copyLoop s).pc = copyAddressAfter s := by
  rw [copy_effect]
  rfl

theorem copy_iterations_reach {n : Nat} (s : CPU) (positive : 0 < n) (limit : n < 2 ^ 64)
    (counter : s.reg 7#5 = BitVec.ofNat 64 n) :
    (copyIterations n s).pc = s.pc + 18#64 ∧ (copyIterations n s).reg 7#5 = 0#64 := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    change (copyIterations n (run copyLoop s)).pc = _ ∧ (copyIterations n (run copyLoop s)).reg 7#5 = _
    let next := run copyLoop s
    have nextCount : next.reg 7#5 = BitVec.ofNat 64 n := by
      change (run copyLoop s).reg 7#5 = _
      rw [copy_effect, (copy_step_cursors s).2.2, counter, BitVec.ofNat_add, BitVec.add_sub_cancel]
    by_cases last : n = 0
    · subst n
      change next.pc = s.pc + 18#64 ∧ next.reg 7#5 = 0#64
      exact ⟨by
        change (run copyLoop s).pc = _
        rw [copy_pc, copyAddressAfter, counter]
        rfl, nextCount⟩
    · obtain ⟨exited, done⟩ := ih next (by omega) (by omega) nextCount
      have returns : next.pc = s.pc := by
        change (run copyLoop s).pc = _
        rw [copy_pc, copyAddressAfter, counter, if_neg]
        intro incorrect
        have value := congrArg BitVec.toNat incorrect
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt limit] at value
        change n + 1 = 1 at value
        exact last (by omega)
      exact ⟨exited.trans (congrArg (· + 18#64) returns), done⟩

end Crypto.Kzg.FrInverse.RISCV64
