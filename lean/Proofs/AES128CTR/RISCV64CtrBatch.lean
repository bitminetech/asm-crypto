import Proofs.AES128CTR.RISCV64CtrControl
import Proofs.AES128CTR.RISCV64EncryptRound
import Proofs.AES128CTR.CounterBatch

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word)

def ctrStageStep (s : CPU) : CPU := runDecoded ctrStageLatch (ctrIncrement (runDecoded storeCounterCode s))

def ctrStageKeeps (r : Reg) : Prop := r ≠ 5#5 ∧ r ≠ 6#5 ∧ r ≠ 7#5 ∧ r ≠ 22#5 ∧ r ≠ 23#5 ∧ r ≠ 24#5 ∧ r ≠ 31#5

structure CtrStageResult (base : BitVec 64) (s out : CPU) (i : Fin 4) : Prop where
  bytes : out.mem = (s.mem.write64 (stageAddress s) (Arm64.rev64 (counterRegisters s).high)).write64
    (stageAddress s + 8#64) (Arm64.rev64 (counterRegisters s).low)
  nextCounter : counterRegisters out = (counterRegisters s).advance (ctrMode s)
  index : out.reg 24#5 = BitVec.ofNat 64 (16 * (i.val + 1))
  registers : ∀ r, ctrStageKeeps r → out.reg r = s.reg r
  pc : out.pc = ctrXorPC base (if i.val + 1 < 4 then 0xc0 else 0x170)

attribute [local irreducible] runDecoded ctrIncrement

set_option maxRecDepth 8192 in
theorem ctr_stage_step_effect (base : BitVec 64) (s : CPU) (i : Fin 4)
    (pc : s.pc = ctrXorPC base 0xc0) (index : s.reg 24#5 = BitVec.ofNat 64 (16 * i.val)) :
    CtrStageResult base s (ctrStageStep s) i := by
  let stored := runDecoded storeCounterCode s
  let advanced := ctrIncrement stored
  let out := runDecoded ctrStageLatch advanced
  obtain ⟨memory, storePC, storeReg⟩ := store_counter_effect s
  have gate : stored.pc = ctrXorPC base 0x144 := by
    rw [show stored.pc = _ from storePC, pc]
    exact ctr_pc_plus base 0xc0 132
  obtain ⟨counter, mem, incReg, incPC⟩ := ctr_increment_effect base stored gate
  have count : advanced.reg 24#5 = BitVec.ofNat 64 (16 * i.val) :=
    (incReg _ (by decide) (by decide) (by decide) (by decide)).trans ((storeReg _ (by decide) (by decide)).trans index)
  obtain ⟨next, body, latchReg, cursor⟩ := ctr_stage_latch_effect base advanced i incPC count
  have mode : ctrMode stored = ctrMode s := by
    unfold ctrMode
    rw [storeReg 21#5 (by decide) (by decide)]
  have original : counterRegisters stored = counterRegisters s := by
    unfold counterRegisters
    rw [storeReg 22#5 (by decide) (by decide), storeReg 23#5 (by decide) (by decide)]
  have after : counterRegisters out = counterRegisters advanced := by
    unfold counterRegisters
    rw [show out.reg 22#5 = _ from latchReg 22#5 (by decide) (by decide),
      show out.reg 23#5 = _ from latchReg 23#5 (by decide) (by decide)]
  change CtrStageResult base s out i
  refine ⟨body.trans (mem.trans memory), ?_, next, ?_, cursor⟩
  · rw [after, counter, mode, original]
  · intro r h
    rcases h with ⟨a, b, c, d, e, f, g⟩
    exact (latchReg r f a).trans ((incReg r d e b c).trans (storeReg r a g))

def ctrStageBatch (s : CPU) : Nat → CPU
  | 0 => s
  | n + 1 => ctrStageStep (ctrStageBatch s n)

private def stageWord (s : CPU) (i : Nat) : BitVec 64 := batchWords (counterRegisters s) (ctrMode s) (Fin.ofNat 8 i)

structure CtrBatchResult (base : BitVec 64) (s out : CPU) (n : Nat) : Prop where
  bytes : out.mem = writeWords s.mem (s.reg 2#5) (stageWord s) (2 * n)
  nextCounter : counterRegisters out = Nat.repeat (fun c => CounterWords.advance c (ctrMode s)) n (counterRegisters s)
  index : out.reg 24#5 = BitVec.ofNat 64 (16 * n)
  registers : ∀ r, ctrStageKeeps r → out.reg r = s.reg r
  pc : out.pc = ctrXorPC base (if n = 4 then 0x170 else 0xc0)

private theorem stage_word_pair (base : BitVec 64) (s prior : CPU) (n : Nat) (inside : n < 4)
    (before : CtrBatchResult base s prior n) :
    stageWord s (2 * n) = Arm64.rev64 (counterRegisters prior).high ∧
    stageWord s (2 * n + 1) = Arm64.rev64 (counterRegisters prior).low := by
  have high : (Fin.ofNat 8 (2 * n)).val = 2 * n := Nat.mod_eq_of_lt (by omega)
  have low : (Fin.ofNat 8 (2 * n + 1)).val = 2 * n + 1 := Nat.mod_eq_of_lt (by omega)
  simp only [stageWord, batchWords, high, low, show 2 * n % 2 = 0 by omega,
    show (2 * n + 1) % 2 = 1 by omega, show 2 * n / 2 = n by omega,
    show (2 * n + 1) / 2 = n by omega, if_true, Nat.one_ne_zero, if_false]
  exact ⟨congrArg (fun c : CounterWords => Arm64.rev64 c.high) before.nextCounter.symm,
    congrArg (fun c : CounterWords => Arm64.rev64 c.low) before.nextCounter.symm⟩

attribute [local irreducible] ctrStageStep

theorem ctr_stage_batch_effect (base : BitVec 64) (s : CPU) (n : Nat) (bound : n ≤ 4)
    (index : s.reg 24#5 = 0#64) (pc : s.pc = ctrXorPC base 0xc0) : CtrBatchResult base s (ctrStageBatch s n) n := by
  induction n with
  | zero => exact ⟨rfl, rfl, index, fun _ _ => rfl, pc⟩
  | succ n ih =>
    let prior := ctrStageBatch s n
    let i : Fin 4 := ⟨n, by omega⟩
    have before : CtrBatchResult base s prior n := ih (by omega)
    have atStore : prior.pc = ctrXorPC base 0xc0 := by rw [before.pc, if_neg (by omega : n ≠ 4)]
    have last := ctr_stage_step_effect base prior i atStore before.index
    have mode : ctrMode prior = ctrMode s := by
      unfold ctrMode
      rw [before.registers 21#5 (by unfold ctrStageKeeps; decide)]
    change CtrBatchResult base s (ctrStageStep prior) (n + 1)
    refine ⟨?_, ?_, last.index, fun r keep => (last.registers r keep).trans (before.registers r keep), ?_⟩
    · have first : s.reg 2#5 + BitVec.ofNat 64 (8 * (2 * n)) = stageAddress prior := by
        rw [stageAddress, before.registers 2#5 (by unfold ctrStageKeeps; decide), before.index, show 8 * (2 * n) = 16 * n by omega]
      have second : s.reg 2#5 + BitVec.ofNat 64 (8 * (2 * n + 1)) = stageAddress prior + 8#64 := by
        rw [← first, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (2 * n + 1) = 8 * (2 * n) + 8 by omega]
      obtain ⟨high, low⟩ := stage_word_pair base s prior n i.isLt before
      rw [last.bytes, before.bytes, show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
        writeWords, writeWords, first, second, high, low]
    · rw [last.nextCounter, before.nextCounter, mode]
      rfl
    · rw [last.pc]
      change ctrXorPC base (if n + 1 < 4 then 0xc0 else 0x170) = _
      by_cases done : n + 1 = 4
      · simp [done]
      · simp [done, show n + 1 < 4 by omega]

theorem ctr_batch_words (base : BitVec 64) (s out : CPU) (batch : CtrBatchResult base s out 4) :
    readPlanesAt out (s.reg 2#5) = batchWords (counterRegisters s) (ctrMode s) := by
  funext i
  unfold readPlanesAt mixLaneAddress
  rw [batch.bytes]
  have word := writeWords_word s.mem (s.reg 2#5) (stageWord s) 8 i.val i.isLt (by decide)
  have index : Fin.ofNat 8 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  exact word.trans (by rw [stageWord, index])

end Crypto.AES128CTR.RISCV64
