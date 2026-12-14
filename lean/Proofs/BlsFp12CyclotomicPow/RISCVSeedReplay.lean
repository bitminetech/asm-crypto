import Proofs.BlsFp12CyclotomicPow.RISCVSeedLoops
import Proofs.BlsFp12CyclotomicPow.RISCVEntryReplay

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4500000

namespace Crypto.BlsFp12CyclotomicPow.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg Instruction Width reg_put reg_advance memory_put)
open Crypto.Baseline
open Crypto.BlsFp12Conjugate (copiedRegion copied_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)

def copySet (one : Bool) : Nat := if one then 0x34 else 0x64

theorem copy_checks (one : Bool) : checkFragment (copySet one) copyCycle = true := by
  cases one <;> decide +kernel

theorem zeros_check : checkFragment 0x4e zeroCycle = true := by decide +kernel

theorem word_copy_grants (s : CPU)
    (read : (Access.read (s.reg 29#5) .double).permitted s.mem = true)
    (write : (Access.write (s.reg 30#5) .double).permitted s.mem = true) :
    DataGrants copyCycle s := by
  change ((Access.read (s.reg 29#5 + 0#64) .double).permitted s.mem && true = true) ∧ _
  rw [BitVec.add_zero]
  refine ⟨by simpa using read, ?_, rfl, rfl, rfl, rfl, trivial⟩
  let next := (scalar (.load .double 28 29 0) 4).step s
  have dst : next.reg 30#5 = s.reg 30#5 := by
    simp (config := {decide := true}) [next, scalar_step, Instruction.step, reg_put, reg_advance]
  change (Access.write (next.reg 30#5 + 0#64) .double).permitted next.mem && true = true
  rw [BitVec.add_zero, dst]
  simpa using write

theorem word_zero_grants (s : CPU)
    (write : (Access.write (s.reg 30#5) .double).permitted s.mem = true) :
    DataGrants zeroCycle s := by
  refine ⟨?_, rfl, rfl, rfl, trivial⟩
  change (Access.write (s.reg 30#5 + 0#64) .double).permitted s.mem && true = true
  rw [BitVec.add_zero]
  simpa using write

def loopObservations (body : List Op) : Nat → CPU → List (List Access)
  | 0, _ => []
  | n + 1, s => loopObservations body n s ++ observations body (loop body n s)

@[simp] theorem loopObservations_length (body : List Op) (n : Nat) (s : CPU) :
    (loopObservations body n s).length = n * body.length := by
  induction n with
  | zero => simp [loopObservations]
  | succ n ih => simp [loopObservations, ih, Nat.succ_mul]

theorem copy_replay {start s : CPU} (off : Nat) (check : checkFragment off copyCycle = true) (placed : Placed start s)
    (pc : s.pc = start.pc + BitVec.ofNat 64 off)
    (total : Nat) (fits : total ≤ 72) (cnt : s.reg 7 = BitVec.ofNat 64 total)
    (d : (copiedRegion (s.reg 30) total).Valid) (r : (copiedRegion (s.reg 29) total).Valid)
    (apart : (copiedRegion (s.reg 30) total).Disjoint (copiedRegion (s.reg 29) total))
    (reads : ReadWindow (copiedRegion (s.reg 29) total) s.mem)
    (writes : WriteWindow (copiedRegion (s.reg 30) total) s.mem)
    (n : Nat) (runs : n ≤ total) :
    LinkedReplay start.pc s (loopObservations copyCycle n s) (loop copyCycle n s) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    have earlier := ih (by omega)
    let mid := loop copyCycle n s
    obtain ⟨copy, atPC⟩ := copy_prefix s total fits d r apart cnt n (by omega)
    have stays : mid.pc = start.pc + BitVec.ofNat 64 off := by
      rw [atPC, if_neg (by omega), pc]
    have ready := earlier.keeps_placement placed
    have srcEq : mid.reg 29#5 = (copiedRegion (s.reg 29) total).base + BitVec.ofNat 64 (8 * n) := copy.source
    have dstEq : mid.reg 30#5 = (copiedRegion (s.reg 30) total).base + BitVec.ofNat 64 (8 * n) := copy.target
    have rd : (Access.read (mid.reg 29#5) .double).permitted mid.mem = true := by
      rw [srcEq]
      exact earlier.granted _ (reads _ (by omega) (by change 8 * n + 8 ≤ 8 * total; omega))
    have wr : (Access.write (mid.reg 30#5) .double).permitted mid.mem = true := by
      rw [dstEq]
      exact earlier.granted _ (writes _ (by omega) (by change 8 * n + 8 ≤ 8 * total; omega))
    have after := replay_observations (fragment_ready check stays ready (word_copy_grants mid rd wr)) ready
    rw [loop_succ]
    exact earlier.append after

theorem zero_replay {start s : CPU} (placed : Placed start s)
    (pc : s.pc = start.pc + 0x4e#64)
    (total : Nat) (fits : total ≤ 72) (cnt : s.reg 7 = BitVec.ofNat 64 total)
    (writes : WriteWindow (copiedRegion (s.reg 30) total) s.mem) (n : Nat) (runs : n ≤ total) :
    LinkedReplay start.pc s (loopObservations zeroCycle n s) (loop zeroCycle n s) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    have earlier := ih (by omega)
    let mid := loop zeroCycle n s
    obtain ⟨zero, atPC⟩ := zero_prefix s total fits cnt n (by omega)
    have stays : mid.pc = start.pc + 0x4e#64 := by rw [atPC, if_neg (by omega), pc]
    have ready := earlier.keeps_placement placed
    have dstEq : mid.reg 30#5 = (copiedRegion (s.reg 30) total).base + BitVec.ofNat 64 (8 * n) := zero.target
    have wr : (Access.write (mid.reg 30#5) .double).permitted mid.mem = true := by
      rw [dstEq]
      exact earlier.granted _ (writes _ (by omega) (by change 8 * n + 8 ≤ 8 * total; omega))
    have after := replay_observations (fragment_ready zeros_check stays ready (word_zero_grants mid wr)) ready
    rw [loop_succ]
    exact earlier.append after

private theorem branch_register (s : CPU) (r : Reg) (offset : Addr) :
    ((scalar (.branch .ne 7 0 offset) 4).step s).reg r = s.reg r := by
  rw [branch_nomem]
  split <;> rfl

theorem copy_reg (s : CPU) (r : Reg)
    (t2 : r ≠ 7#5) (t3 : r ≠ 28#5) (t4 : r ≠ 29#5) (t5 : r ≠ 30#5) :
    (execute copyCycle s).reg r = s.reg r := by
  change (execute ((copyCycle.take 5) ++ [scalar (.branch .ne 7 0 (-14#64)) 4]) s).reg r = _
  rw [execute_append]
  change ((scalar (.branch .ne 7 0 (-14#64)) 4).step (execute (copyCycle.take 5) s)).reg r = _
  rw [branch_register]
  by_cases zero : r = 0#5
  · rw [zero]
    exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · simp (config := {decide := true}) [copyCycle, execute, scalar_step, Instruction.step, Width.load, Width.store,
      reg_put, reg_advance, Crypto.RISCV64.reg_write, t2, t3, t4, t5, zero]

theorem zero_reg (s : CPU) (r : Reg) (t2 : r ≠ 7#5) (t5 : r ≠ 30#5) :
    (execute zeroCycle s).reg r = s.reg r := by
  change (execute ((zeroCycle.take 3) ++ [scalar (.branch .ne 7 0 (-8#64)) 4]) s).reg r = _
  rw [execute_append]
  change ((scalar (.branch .ne 7 0 (-8#64)) 4).step (execute (zeroCycle.take 3) s)).reg r = _
  rw [branch_register]
  by_cases zero : r = 0#5
  · rw [zero]
    exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · simp (config := {decide := true}) [zeroCycle, execute, scalar_step, Instruction.step, Width.store,
      reg_put, reg_advance, Crypto.RISCV64.reg_write, t2, t5, zero]

theorem copy_loop_reg (s : CPU) (r : Reg) (n : Nat) (a : r ≠ 7) (b : r ≠ 28) (c : r ≠ 29) (d : r ≠ 30) :
    (loop copyCycle n s).reg r = s.reg r := by
  induction n with
  | zero => rfl
  | succ n ih => rw [loop_succ, copy_reg _ _ a b c d, ih]

theorem zero_loop_reg (s : CPU) (r : Reg) (n : Nat) (a : r ≠ 7) (b : r ≠ 30) :
    (loop zeroCycle n s).reg r = s.reg r := by
  induction n with
  | zero => rfl
  | succ n ih => rw [loop_succ, zero_reg _ _ a b, ih]

end Crypto.BlsFp12CyclotomicPow.RISCV64
