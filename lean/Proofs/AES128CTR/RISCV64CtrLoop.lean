import Proofs.AES128CTR.RISCV64CtrIteration
import Proofs.AES128CTR.ARM64CTRLoop

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.ChaCha20 (atByte atByte_add)
open Crypto.AES128CTR.ARM64 (completed_succ repeat_add)

def ctrRemaining (s : CPU) : Nat := (s.reg 20#5).toNat
def ctrCompleted (s : CPU) (n : Nat) : Nat := min (ctrRemaining s) (64 * n)
def ctrBatches (s : CPU) : Nat := (ctrRemaining s + 63) / 64

def runCtrBatches (s : CPU) : Nat → CPU
  | 0 => s
  | n + 1 => runCtrIteration (runCtrBatches s n)

structure CtrBatchProgress (base : BitVec 64) (s out : CPU) (n : Nat) : Prop where
  count : ctrRemaining out = ctrRemaining s - 64 * n
  source : copySource out = atByte (copySource s) (ctrCompleted s n)
  target : copyTarget out = atByte (copyTarget s) (ctrCompleted s n)
  schedule : out.reg 9#5 = s.reg 9#5
  counter : counterRegisters out = Nat.repeat (fun c => CounterWords.advance c (ctrMode s)) (4 * n) (counterRegisters s)
  stack : out.reg 2#5 = s.reg 2#5
  mode : ctrMode out = ctrMode s
  pc : out.pc = ctrXorPC base 0xba

attribute [local irreducible] runCtrIteration ctrStaged ctrCipherBatch

set_option maxRecDepth 8192 in
theorem ctr_batches_effect (base : BitVec 64) (s : CPU) (n : Nat)
    (pc : s.pc = ctrXorPC base 0xba) (aligned : base.toNat % 2 = 0)
    (access : ∀ i < n, CtrIterationAccess (runCtrBatches s i)) :
    CtrBatchProgress base s (runCtrBatches s n) n := by
  induction n with
  | zero =>
    refine ⟨by simp [runCtrBatches], ?_, ?_, rfl, rfl, rfl, rfl, pc⟩ <;>
      simp [ctrCompleted, atByte, runCtrBatches]
  | succ n ih =>
    let prior := runCtrBatches s n
    have early := ih (fun i h => access i (by omega))
    have current := ctr_iteration_effect base prior early.pc aligned (access n (Nat.lt_succ_self n))
    change CtrBatchProgress base s (runCtrIteration prior) (n + 1)
    unfold CtrIterationResult at current
    generalize ctrStaged prior = staged at current
    generalize ctrCipherBatch prior = encrypted at current
    generalize runCtrIteration prior = out at current ⊢
    have width : ctrChunkSize prior = min 64 (ctrRemaining s - 64 * n) := by
      change min 64 (ctrRemaining prior) = _
      rw [early.count]
    have fits : ctrChunkSize prior < 2 ^ 64 := lt_of_le_of_lt (Nat.min_le_left ..) (by decide)
    have smaller : BitVec.ofNat 64 (ctrChunkSize prior) ≤ prior.reg 20#5 := by
      rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
      exact Nat.min_le_right _ _
    have total : ctrCompleted s n + ctrChunkSize prior = ctrCompleted s (n + 1) := by
      rw [width, ctrCompleted, ctrCompleted, completed_succ]
    refine ⟨?_, ?_, ?_, current.schedule.trans early.schedule, ?_, current.stack.trans early.stack,
      current.mode.trans early.mode, current.pc⟩
    · unfold ctrRemaining
      rw [current.count, BitVec.toNat_sub_of_le smaller, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits, width]
      change ctrRemaining prior - min 64 (ctrRemaining s - 64 * n) = ctrRemaining s - 64 * (n + 1)
      rw [early.count, Nat.mul_succ]
      by_cases enough : 64 ≤ ctrRemaining s - 64 * n
      · rw [Nat.min_eq_left enough]
        omega
      · rw [Nat.min_eq_right (by omega : ctrRemaining s - 64 * n ≤ 64)]
        omega
    · rw [current.source, early.source, atByte_add, total]
    · rw [current.target, early.target, atByte_add, total]
    · rw [current.nextCounter, early.mode, early.counter, repeat_add, Nat.mul_succ]

def ctrXorBeforeReturn (s : CPU) : CPU := ctrEmptyCheck.step (runCtrBatches s (ctrBatches s))

theorem ctr_loop_exhausted (base : BitVec 64) (s : CPU)
    (pc : s.pc = ctrXorPC base 0xba) (aligned : base.toNat % 2 = 0)
    (access : ∀ i < ctrBatches s, CtrIterationAccess (runCtrBatches s i)) :
    let before := runCtrBatches s (ctrBatches s)
    ctrXorBeforeReturn s = {before with pc := ctrXorPC base 0x1c8} ∧ before.reg 20#5 = 0#64 := by
  let before := runCtrBatches s (ctrBatches s)
  have progress := ctr_batches_effect base s (ctrBatches s) pc aligned access
  have covers : ctrRemaining s ≤ 64 * ctrBatches s := by unfold ctrBatches; omega
  have exhausted : before.reg 20#5 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    change ctrRemaining before = 0
    exact progress.count.trans (Nat.sub_eq_zero_of_le covers)
  have guard := ctr_empty_check_effect base before progress.pc
  rw [if_pos exhausted] at guard
  exact ⟨guard, exhausted⟩

end Crypto.AES128CTR.RISCV64
