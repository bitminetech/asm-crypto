import Proofs.AES128CTR.ARM64CounterIO
import Proofs.AES128CTR.ARM64Registers
import Proofs.AES128CTR.CounterBatch
import Proofs.ARM64.ImportedArithmetic

namespace Crypto.AES128CTR.ARM64

open Crypto.Reference (CTRIncrement)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite writeWords_word)
open Crypto.Keccak256.ARM64 (decodeChunk)
open Crypto.Poly1305.ARM64 (run_append)

def batchIndex (s : Arm64.State) : BitVec 64 := s.readReg64 .x9
def ctrMode (s : Arm64.State) : CTRIncrement := if s.readReg64 .x23 = 0#64 then .full else .low32

def selectCounterMode : Arm64.Instr := .cbz .W64 true .x23 16#64
def afterFullCounter : Arm64.Instr := .b 12#64
def initializeBatchIndex : Arm64.Instr := .moveWide .W64 .MOVZ .x9 0#16 0
def batchControl : List Arm64.Instr :=
  [.addSubImm .W64 .ADD .x9 .x9 16#12 false, .addSubImm .W64 .SUBS .xzr .x9 64#12 false, .bCond .CC (-48#64)]

set_option maxRecDepth 4096 in
theorem batch_bound :
    ctrXorInstructions[0x44 / 4]?.bind decodeChunk = some initializeBatchIndex ∧
    ((ctrXorInstructions.drop (0x48 / 4)).take 13).mapM decodeChunk =
      some (storeCounterCode ++ [selectCounterMode] ++ incrementCode .full ++ [afterFullCounter] ++
        incrementCode .low32 ++ batchControl) := by
  decide +kernel

def runBatchIncrement (s : Arm64.State) : Arm64.State :=
  let selected := runDecoded [selectCounterMode] s
  match ctrMode s with
  | .full => runDecoded (incrementCode .full ++ [afterFullCounter]) selected
  | .low32 => runDecoded (incrementCode .low32) selected

theorem select_counter_mode_effect (s : Arm64.State) :
    runDecoded [selectCounterMode] s =
      s.setPC (s.pc + (if s.readReg64 .x23 = 0#64 then 4#64 else 16#64)) := by
  by_cases mode : s.readReg64 .x23 = 0#64 <;>
    simp [selectCounterMode, runDecoded, Arm64.execInstWithSvc, Arm64.State.readReg,
      Arm64.State.setPC, Arm64.State.advancePC, mode]

def batchRegisters (r : Nat) : Bool := decide (r = 9 ∨ (19 ≤ r ∧ r ≤ 23))
def ctrRegisters (r : Nat) : Bool := decide (19 ≤ r ∧ r ≤ 23)

set_option maxRecDepth 4096 in
theorem run_batch_increment_effect (s : Arm64.State) :
    let out := runBatchIncrement s
    counterRegisters out = (counterRegisters s).advance (ctrMode s) ∧ out.mem = s.mem ∧
      out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 24#64 ∧ RegisterFrame batchRegisters s out := by
  have selected : RegisterFrame batchRegisters s (runDecoded [selectCounterMode] s) :=
    decoded_register_frame _ [selectCounterMode] _ (by decide +kernel)
  by_cases mode : s.readReg64 .x23 = 0#64
  · let after := s.setPC (s.pc + 4#64)
    have choose : runDecoded [selectCounterMode] s = after := by rw [select_counter_mode_effect, if_pos mode]
    have frame := decoded_register_frame batchRegisters (incrementCode .full ++ [afterFullCounter]) after (by decide +kernel)
    obtain ⟨value, mem, status, sp, pc⟩ := increment_full_effect after
    have jump (c : Arm64.State) : runDecoded [afterFullCounter] c = c.setPC (c.pc + 12#64) := rfl
    simp only [runBatchIncrement, choose, ctrMode, mode, if_true, run_append, jump]
    refine ⟨value, mem, sp, status, ?_, ?_⟩
    · rw [pc]
      change s.pc + 4#64 + 8#64 + 12#64 = _
      simp [BitVec.add_assoc]
    · rw [choose] at selected
      exact selected.trans frame
  · let after := s.setPC (s.pc + 16#64)
    have choose : runDecoded [selectCounterMode] s = after := by rw [select_counter_mode_effect, if_neg mode]
    have frame := decoded_register_frame batchRegisters (incrementCode .low32) after (by decide +kernel)
    obtain ⟨value, mem, status, sp, pc⟩ := increment_low32_effect after
    simp only [runBatchIncrement, choose, ctrMode, mode, if_false]
    refine ⟨value, mem, sp, status, ?_, ?_⟩
    · rw [pc]
      change s.pc + 16#64 + 8#64 = _
      simp [BitVec.add_assoc]
    · rw [choose] at selected
      exact selected.trans frame

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1650000 in
theorem batch_control_effect (s : Arm64.State) (i : Fin 4)
    (index : batchIndex s = BitVec.ofNat 64 (16 * i.val)) :
    let out := runDecoded batchControl s
    batchIndex out = BitVec.ofNat 64 (16 * (i.val + 1)) ∧ counterRegisters out = counterRegisters s ∧
      out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status ∧
      out.pc = (if i.val = 3 then s.pc + 12#64 else s.pc - 40#64) := by
  fin_cases i <;> simp [batchIndex, Arm64.State.readReg64, Arm64.RegFile.read] at index
  all_goals
    simp (config := {decide := true}) [batchControl, batchIndex, counterRegisters, runDecoded,
      Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg,
      Arm64.State.setPState, Arm64.ConditionHolds, addWithCarry64_add, Arm64.State.setPC, Arm64.State.advancePC,
      Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write,
      index, BitVec.sub_eq_add_neg, BitVec.add_assoc]

def runBatchStep (s : Arm64.State) : Arm64.State :=
  runDecoded batchControl (runBatchIncrement (runDecoded storeCounterCode s))

def storeCounterPair (mem : Arm64.Memory) (address : BitVec 64) (c : CounterWords) : Arm64.Memory :=
  (mem.write64 address (Arm64.rev64 c.high)).write64 (address + 8#64) (Arm64.rev64 c.low)

set_option maxRecDepth 4096 in
theorem run_batch_step_effect (s : Arm64.State) (i : Fin 4) (index : batchIndex s = BitVec.ofNat 64 (16 * i.val))
    (high : s.mem.canWrite (stagingAddress s) 8 = true) (low : s.mem.canWrite (stagingAddress s + 8#64) 8 = true) :
    let out := runBatchStep s
    out.mem = storeCounterPair s.mem (stagingAddress s) (counterRegisters s) ∧
      counterRegisters out = (counterRegisters s).advance (ctrMode s) ∧ batchIndex out = BitVec.ofNat 64 (16 * (i.val + 1)) ∧
      out.sp = s.sp ∧ out.status = s.status ∧ out.pc = (if i.val = 3 then s.pc + 52#64 else s.pc) ∧
      RegisterFrame ctrRegisters s out := by
  let staged := runDecoded storeCounterCode s
  obtain ⟨written, sameCounter, sp, status, pc⟩ := store_counter_effect s high low
  have frame := decoded_register_frame batchRegisters storeCounterCode s (by decide +kernel)
  let incremented := runBatchIncrement staged
  obtain ⟨counter, mem, incSP, incStatus, incPC, incRegs⟩ := run_batch_increment_effect staged
  have regs := frame.trans incRegs
  have stillIndex : batchIndex incremented = batchIndex s := regs.regs 9 (by decide)
  have sameMode : ctrMode staged = ctrMode s := by
    have flag : staged.readReg64 .x23 = s.readReg64 .x23 := frame.regs 23 (by decide)
    unfold ctrMode
    rw [flag]
  obtain ⟨next, keptCounter, keptMem, stack, live, branch⟩ := batch_control_effect incremented i (stillIndex.trans index)
  have control := decoded_register_frame ctrRegisters batchControl incremented (by decide +kernel)
  have covers (r : BitVec 5) (saved : ctrRegisters r.toNat = true) : batchRegisters r.toNat = true := by
    exact decide_eq_true (Or.inr (of_decide_eq_true saved))
  have preserved : RegisterFrame ctrRegisters s incremented :=
    ⟨fun r saved => regs.regs r (covers r saved), regs.vectors, regs.fpsr, regs.threadPointer⟩
  refine ⟨keptMem.trans (mem.trans written), ?_, next, stack.trans (incSP.trans sp), live.trans (incStatus.trans status),
    ?_, preserved.trans control⟩
  · change counterRegisters (runDecoded batchControl incremented) = _
    rw [keptCounter, counter, sameCounter, sameMode]
  · change (runDecoded batchControl incremented).pc = _
    rw [branch, incPC, pc]
    by_cases last : i.val = 3 <;> simp [last, BitVec.sub_eq_add_neg, BitVec.add_assoc]

def runBatch (s : Arm64.State) : Nat → Arm64.State
  | 0 => s
  | n + 1 => runBatchStep (runBatch s n)

def nativeBatchWords (s : Arm64.State) (i : Nat) : BitVec 64 :=
  batchWords (counterRegisters s) (ctrMode s) (Fin.ofNat 8 i)

attribute [local irreducible] runBatchStep

set_option maxRecDepth 4096 in
theorem run_batch_effect (s : Arm64.State) (count : Nat) (bound : count ≤ 4)
    (zero : batchIndex s = 0#64)
    (writes : ∀ i : Fin 8, s.mem.canWrite (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    let out := runBatch s count
    out.mem = writeWords s.mem s.sp (nativeBatchWords s) (2 * count) ∧
      counterRegisters out = Nat.repeat (fun c => CounterWords.advance c (ctrMode s)) count (counterRegisters s) ∧
      batchIndex out = BitVec.ofNat 64 (16 * count) ∧ out.sp = s.sp ∧ out.status = s.status ∧
      out.pc = (if count = 4 then s.pc + 52#64 else s.pc) ∧ RegisterFrame ctrRegisters s out := by
  induction count with
  | zero => exact ⟨rfl, rfl, zero, rfl, rfl, rfl, RegisterFrame.refl _ _⟩
  | succ n ih =>
    let i : Fin 4 := ⟨n, by omega⟩
    let prior := runBatch s n
    obtain ⟨mem, counter, index, sp, status, pc, regs⟩ := ih (by omega)
    have address : stagingAddress prior = s.sp + BitVec.ofNat 64 (16 * n) := by
      unfold stagingAddress
      change prior.sp + batchIndex prior = _
      rw [sp, index]
    have highAddress : s.sp + BitVec.ofNat 64 (8 * (2 * n)) = stagingAddress prior := by
      rw [address, show 8 * (2 * n) = 16 * n by omega]
    have lowAddress : s.sp + BitVec.ofNat 64 (8 * (2 * n + 1)) = stagingAddress prior + 8#64 := by
      rw [address, show 8 * (2 * n + 1) = 16 * n + 8 by omega, BitVec.ofNat_add, BitVec.add_assoc]
    have highRead : prior.mem.canWrite (stagingAddress prior) 8 = true := by
      rw [← highAddress, mem, writeWords_canWrite]
      exact writes ⟨2 * n, by omega⟩
    have lowRead : prior.mem.canWrite (stagingAddress prior + 8#64) 8 = true := by
      rw [← lowAddress, mem, writeWords_canWrite]
      exact writes ⟨2 * n + 1, by omega⟩
    have mode : ctrMode prior = ctrMode s := by
      have flag : prior.readReg64 .x23 = s.readReg64 .x23 := regs.regs 23 (by decide)
      unfold ctrMode
      rw [flag]
    obtain ⟨stored, incremented, next, outSP, outStatus, outPC, outRegs⟩ :=
      run_batch_step_effect prior i index highRead lowRead
    refine ⟨?_, ?_, next, outSP.trans sp, outStatus.trans status, ?_, regs.trans outRegs⟩
    · have highValue : nativeBatchWords s (2 * n) = Arm64.rev64 (counterRegisters prior).high := by
        have fits : 2 * n < 8 := by omega
        unfold nativeBatchWords batchWords
        change Arm64.rev64 (if (2 * n % 8) % 2 = 0 then _ else _) = _
        rw [Nat.mod_eq_of_lt fits, counter]
        simp only [show 2 * n % 2 = 0 by omega, if_true]
        have block : (Fin.ofNat 8 (2 * n)).val / 2 = n := by
          change 2 * n % 8 / 2 = n
          omega
        rw [block]
      have lowValue : nativeBatchWords s (2 * n + 1) = Arm64.rev64 (counterRegisters prior).low := by
        have fits : 2 * n + 1 < 8 := by omega
        unfold nativeBatchWords batchWords
        change Arm64.rev64 (if ((2 * n + 1) % 8) % 2 = 0 then _ else _) = _
        rw [Nat.mod_eq_of_lt fits, counter]
        simp only [show (2 * n + 1) % 2 = 1 by omega, Nat.one_ne_zero, if_false]
        have block : (Fin.ofNat 8 (2 * n + 1)).val / 2 = n := by
          change (2 * n + 1) % 8 / 2 = n
          omega
        rw [block]
      change (runBatchStep prior).mem = _
      rw [stored, storeCounterPair, mem, show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
        writeWords, writeWords, highValue, lowValue, highAddress, lowAddress]
    · change counterRegisters (runBatchStep prior) = _
      rw [incremented, mode, counter]
      rfl
    · change (runBatchStep prior).pc = _
      rw [outPC, pc, if_neg (by omega : n ≠ 4)]
      change (if n = 3 then s.pc + 52#64 else s.pc) = _
      by_cases last : n = 3
      · subst n
        rfl
      · simp [last, show n + 1 ≠ 4 by omega]

theorem batch_words_effect (s : Arm64.State) (zero : batchIndex s = 0#64)
    (writes : ∀ i : Fin 8, s.mem.canWrite (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    let out := runBatch s 4
    (fun i : Fin 8 => out.mem.read64 (s.sp + BitVec.ofNat 64 (8 * i.val))) = batchWords (counterRegisters s) (ctrMode s) ∧
      counterRegisters out = Nat.repeat (fun c => CounterWords.advance c (ctrMode s)) 4 (counterRegisters s) ∧
      out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 52#64 ∧ RegisterFrame ctrRegisters s out := by
  obtain ⟨mem, counter, _, sp, status, pc, frame⟩ := run_batch_effect s 4 (by decide) zero writes
  refine ⟨?_, counter, sp, status, pc, frame⟩
  funext i
  change (runBatch s 4).mem.read64 (s.sp + BitVec.ofNat 64 (8 * i.val)) = _
  rw [mem, writeWords_word _ _ _ _ _ i.isLt (by decide)]
  exact congrArg (batchWords (counterRegisters s) (ctrMode s)) (Fin.ext (Nat.mod_eq_of_lt i.isLt))

end Crypto.AES128CTR.ARM64
