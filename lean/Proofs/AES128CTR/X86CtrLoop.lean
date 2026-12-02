import Proofs.AES128CTR.X86CtrIteration
import Proofs.AES128CTR.ARM64CTRLoop

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Reference (CTRIncrement)
open Crypto.ChaCha20 (atByte atByte_add)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.AES128CTR.ARM64 (completed_succ repeat_add)

def ctrRemaining (s : Cpu) : Nat := (s.regs.get .r13).toNat
def ctrCompleted (s : Cpu) (n : Nat) : Nat := min (ctrRemaining s) (64 * n)
def ctrBatches (s : Cpu) : Nat := (ctrRemaining s + 63) / 64

def runCtrBatches (s : Cpu) (mode : CTRIncrement) : Nat → Cpu
  | 0 => s
  | n + 1 => runCtrIteration (runCtrBatches s mode n) mode

structure CtrBatchProgress (base : Val) (s out : Cpu) (mode : CTRIncrement) (n : Nat) : Prop where
  count : ctrRemaining out = ctrRemaining s - 64 * n
  source : copySource out = atByte (copySource s) (ctrCompleted s n)
  target : copyTarget out = atByte (copyTarget s) (ctrCompleted s n)
  schedule : out.regs.get .rbx = s.regs.get .rbx
  counter : counterRegisters out = Nat.repeat (fun c => CounterWords.advance c mode) (4 * n) (counterRegisters s)
  stack : out.regs.get .rsp = s.regs.get .rsp
  modeWord : out.mem.readSize .q (ctrModeAddress out) = ctrModeWord mode
  live : out.ms = none
  pc : out.rip = ctrXorPC base 0x2c

attribute [local irreducible] runCtrIteration ctrStaged ctrCipherBatch

theorem ctr_batches_effect (base : Val) (s : Cpu) (mode : CTRIncrement) (n : Nat)
    (live : s.ms = none) (pc : s.rip = ctrXorPC base 0x2c) (value : s.mem.readSize .q (ctrModeAddress s) = ctrModeWord mode)
    (access : ∀ i < n, CtrIterationAccess base (runCtrBatches s mode i) mode) :
    CtrBatchProgress base s (runCtrBatches s mode n) mode n := by
  induction n with
  | zero =>
    refine ⟨by simp [runCtrBatches], ?_, ?_, rfl, rfl, rfl, value, live, pc⟩ <;>
      simp [ctrCompleted, atByte, runCtrBatches]
  | succ n ih =>
    let prior := runCtrBatches s mode n
    have early := ih (fun i h => access i (by omega))
    have current := ctr_iteration_effect base prior mode early.live early.pc (access n (Nat.lt_succ_self n))
    change CtrBatchProgress base s (runCtrIteration prior mode) mode (n + 1)
    unfold CtrIterationResult at current
    generalize ctrStaged prior mode = staged at current
    generalize ctrCipherBatch prior mode = encrypted at current
    generalize runCtrIteration prior mode = out at current ⊢
    have width : ctrChunkSize prior = min 64 (ctrRemaining s - 64 * n) := by
      change min 64 (ctrRemaining prior) = _
      rw [early.count]
    have smaller : BitVec.ofNat 64 (ctrChunkSize prior) ≤ prior.regs.get .r13 := by
      rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold ctrChunkSize; have := Nat.min_le_left 64 (prior.regs.get .r13).toNat; omega)]
      exact Nat.min_le_right _ _
    have total : ctrCompleted s n + ctrChunkSize prior = ctrCompleted s (n + 1) := by
      rw [width, ctrCompleted, ctrCompleted, completed_succ]
    refine ⟨?_, ?_, ?_, current.schedule.trans early.schedule, ?_, current.stack.trans early.stack,
      current.modeWord, current.live, current.pc⟩
    · have fits : ctrChunkSize prior < 2 ^ 64 := by unfold ctrChunkSize; have := Nat.min_le_left 64 (prior.regs.get .r13).toNat; omega
      unfold ctrRemaining
      rw [show out.regs.get .r13 = _ from current.count, BitVec.toNat_sub_of_le smaller, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt fits, width]
      change ctrRemaining prior - min 64 (ctrRemaining s - 64 * n) = ctrRemaining s - 64 * (n + 1)
      rw [early.count, Nat.mul_succ]
      by_cases enough : 64 ≤ ctrRemaining s - 64 * n
      · rw [Nat.min_eq_left enough]
        omega
      · rw [Nat.min_eq_right (by omega : ctrRemaining s - 64 * n ≤ 64)]
        omega
    · rw [current.source, early.source, atByte_add, total]
    · rw [current.target, early.target, atByte_add, total]
    · rw [current.nextCounter, early.counter, repeat_add, Nat.mul_succ]

def ctrXorBeforeReturn (s : Cpu) (mode : CTRIncrement) : Cpu :=
  execute ctrEmptyCheck (runCtrBatches s mode (ctrBatches s))

theorem ctr_loop_exhausted (base : Val) (s : Cpu) (mode : CTRIncrement)
    (live : s.ms = none) (pc : s.rip = ctrXorPC base 0x2c) (value : s.mem.readSize .q (ctrModeAddress s) = ctrModeWord mode)
    (access : ∀ i < ctrBatches s, CtrIterationAccess base (runCtrBatches s mode i) mode)
    (exit : canonical (ctrXorPC base 0xd9) = true) :
    let before := runCtrBatches s mode (ctrBatches s)
    let out := ctrXorBeforeReturn s mode
    out.regs = before.regs ∧ out.mem = before.mem ∧ out.regs.get .r13 = 0#64 ∧ out.ms = none ∧
      out.rip = ctrXorPC base 0xd9 := by
  let before := runCtrBatches s mode (ctrBatches s)
  let out := ctrXorBeforeReturn s mode
  have progress := ctr_batches_effect base s mode (ctrBatches s) live pc value access
  have covers : ctrRemaining s ≤ 64 * ctrBatches s := by unfold ctrBatches; omega
  have exhausted : before.regs.get .r13 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    change ctrRemaining before = 0
    exact progress.count.trans (Nat.sub_eq_zero_of_le covers)
  obtain ⟨regs, mem, running, branch⟩ := ctr_empty_check_effect base before progress.live progress.pc exit
  refine ⟨regs, mem, ?_, running, ?_⟩
  · change out.regs.get .r13 = _
    rw [show out.regs = _ from regs]
    exact exhausted
  · change out.rip = _
    rw [show out.rip = _ from branch, if_pos exhausted]

end Crypto.AES128CTR.X86_64
