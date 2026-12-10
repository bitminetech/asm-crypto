import Proofs.BlsFpPow.RISCVStandardSeedValue
import Proofs.BlsFpPow.RISCVStandardTablePath

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.BlsFpPow.RISCV64 (Op execute copyLoop runCopy Copied)

open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.RISCV64.SailPort (ChunkCodePlacement)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFp12Conjugate.RISCV64 (source target)
open Crypto.Poly1305.RISCV64 (scalar)

theorem one_prepare_keeps_input (s : CPU) :
    (execute OneSite.table.prepare s).reg 10#5 = s.reg 10#5 := by
  simp (config := {decide := true}) [execute, OneSite.prepare, OneSite.width, OneSite.remainder,
    Op.step, scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put,
    Crypto.RISCV64.reg_advance, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put,
    Crypto.RISCV64.CPU.reg, Vector.getElem_set]

private def copyCore : List Crypto.Poly1305.RISCV64.Op :=
  [scalar (.load .double 28 29 0) 4, scalar (.store .double 28 30 0) 4,
   scalar (.addi 29 29 8) 2, scalar (.addi 30 30 8) 2, scalar (.addi 7 7 (-1#64)) 2,
   scalar (.branch .ne 7 0 (-14#64)) 4]

private theorem core_keeps (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU) (r : Reg)
    (noWrite : ops.all (fun op => !(op.target == some r)) = true) :
    (execute (ops.map Op.core) s).reg r = s.reg r := by
  induction ops generalizing s with
  | nil => rfl
  | cons op remaining ih =>
    have write : op.target ≠ some r := by
      have checked := List.all_eq_true.mp noWrite op List.mem_cons_self
      simpa only [Bool.not_eq_true', beq_eq_false_iff_ne] using checked
    have tail := List.all_eq_true.mpr fun i h => List.all_eq_true.mp noWrite i (List.mem_cons_of_mem _ h)
    exact (ih (op.step s) tail).trans (op.keeps_register s r write)

private theorem copy_keeps (s : CPU) (n : Nat) (r : Reg)
    (check : copyCore.all (fun op => !(op.target == some r)) = true) :
    (runCopy s n).reg r = s.reg r := by
  induction n with
  | zero => rfl
  | succ n ih => exact (core_keeps copyCore (runCopy s n) r check).trans ih

theorem copy_keeps_input (s : CPU) (n : Nat) : (runCopy s n).reg 10#5 = s.reg 10#5 :=
  copy_keeps s n _ (by decide +kernel)

theorem copy_keeps_counter (s : CPU) (n : Nat) : (runCopy s n).reg 19#5 = s.reg 19#5 :=
  copy_keeps s n _ (by decide +kernel)

private theorem observation_count (ops : List Op) (s : CPU) : (observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op remaining ih => simp only [observations, List.length_cons, ih]

structure Seeded {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  frame : CallerFrame c s
  pc : s.pc = base + 122#64
  one : (slotWords c.cpu s 1).value = montgomeryOne
  input : slotWords c.cpu s 2 = readLimbs c.cpu.mem (inputArea c.cpu).base

def oneSeedStart (s : CPU) : CPU := execute OneSite.table.prepare (execute capture s)
def oneSeedEnd (s : CPU) : CPU := runCopy (oneSeedStart s) 6
def inputSeedStart (s : CPU) : CPU := execute inputPointers (oneSeedEnd s)
def seededOutput (s : CPU) : CPU := runCopy (inputSeedStart s) 6

def seedEvents (s : CPU) : List (List Access) :=
  let one := oneSeedStart s
  let input := inputSeedStart s
  (((observations capture s ++ observations OneSite.table.prepare (execute capture s)) ++
    repeatedCopyEvents one.pc (source one) (target one) 6) ++ observations inputPointers (oneSeedEnd s)) ++
    repeatedCopyEvents input.pc (source input) (target input) 6

theorem seed_count (s : CPU) : (seedEvents s).length = 96 := rfl

structure SeedAddresses (base : Addr) (s : CPU) : Prop where
  onePC : (oneSeedStart s).pc = base + 78#64
  oneSource : source (oneSeedStart s) = oneAddress base
  oneDestination : target (oneSeedStart s) = (slot s 1).base
  inputEntry : (oneSeedEnd s).pc = base + 96#64
  inputPC : (inputSeedStart s).pc = base + 104#64
  inputSource : source (inputSeedStart s) = (inputArea s).base
  inputDestination : target (inputSeedStart s) = (slot s 2).base

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem table_seeds_exact {base : Addr} (c : Invocation base) :
    Serial base c.cpu (seedEvents c.cpu) (seededOutput c.cpu) ∧ Seeded c (seededOutput c.cpu) ∧ SeedAddresses base c.cpu := by
  obtain ⟨prologue, captured⟩ := capture_path c
  let grabbed := execute capture c.cpu
  have grabFrame := caller_captured c prologue captured
  have pcOne : grabbed.pc = base + BitVec.ofNat 64 OneSite.table.offset := by
    rw [captured.pc, c.pc]
    rfl
  obtain ⟨setOne, argsOne⟩ := OneSite.table.prepare_serial c pcOne
    (prologue.keeps_own_code c.wrapper c.wrapperPlacement) (prologue.keeps_placement c.wrapperPlacement)
  let fromOne := execute OneSite.table.prepare grabbed
  have oneFrame := grabFrame.pure argsOne.stack argsOne.destination argsOne.exponent argsOne.memory
  have atOne : fromOne.pc = base + BitVec.ofNat 64 CopySite.tableOne.offset := by
    rw [argsOne.pc, pcOne, BitVec.add_assoc]
    rfl
  have toOne : target fromOne = (slot c.cpu 1).base := by
    rw [argsOne.dst, grabFrame.work.stack, slot_address]
    rfl
  have first := prologue.append setOne
  obtain ⟨copyOne, oneDone, copiedOne, valueOne⟩ := seed_slot_exact c .tableOne 1 oneFrame c.one rfl
    c.stackOne c.readableOne argsOne.src toOne argsOne.count atOne
    (first.keeps_own_code c.wrapper c.wrapperPlacement) (first.keeps_placement c.wrapperPlacement)
  let afterOne := runCopy fromOne 6
  have next : afterOne.pc = base + BitVec.ofNat 64 96 := by
    rw [copiedOne.pc, if_pos rfl, atOne, BitVec.add_assoc]
    rfl
  have aroundOne := first.append copyOne
  obtain ⟨setInput, argsInput⟩ := input_prepare_serial c next
    (aroundOne.keeps_own_code c.wrapper c.wrapperPlacement) (aroundOne.keeps_placement c.wrapperPlacement)
  let fromInput := execute inputPointers afterOne
  have inputFrame := oneDone.pure argsInput.stack argsInput.destination argsInput.exponent argsInput.memory
  have atCopy : fromInput.pc = base + BitVec.ofNat 64 CopySite.tableBase.offset := by
    rw [argsInput.pc, next, BitVec.add_assoc]
    rfl
  have rhs : source fromInput = (inputArea c.cpu).base := by
    rw [argsInput.src, copy_keeps_input, one_prepare_keeps_input, captured.source]
    rfl
  have dest : target fromInput = (slot c.cpu 2).base := by
    rw [argsInput.dst, oneDone.work.stack, slot_address]
    rfl
  have before := aroundOne.append setInput
  obtain ⟨copyInput, ready, copiedInput, valueInput⟩ := seed_slot_exact c .tableBase 2 inputFrame c.input rfl
    c.stackInput c.readableInput rhs dest argsInput.count atCopy
    (before.keeps_own_code c.wrapper c.wrapperPlacement) (before.keeps_placement c.wrapperPlacement)
  refine ⟨before.append copyInput, ⟨ready, ?_, ?_, valueInput⟩, ⟨atOne, argsOne.src, toOne, next, atCopy, rhs, dest⟩⟩
  · change (runCopy fromInput 6).pc = _
    rw [copiedInput.pc, if_pos rfl, atCopy, BitVec.add_assoc]
    rfl
  · have apart : (slot c.cpu 2).Disjoint (slot c.cpu 1) :=
      fun p hit => slot_separate c 1 2 (by decide) p ⟨hit.2, hit.1⟩
    change (slotWords c.cpu (runCopy fromInput 6) 1).value = _
    rw [Copied.keeps_slot c copiedInput dest apart, slotWords, argsInput.memory, ← slotWords, valueOne]
    exact c.matchingOne

theorem table_seeds {base : Addr} (c : Invocation base) :
    ∃ out events, events.length = 96 ∧ Serial base c.cpu events out ∧ Seeded c out := by
  obtain ⟨run, done, _⟩ := table_seeds_exact c
  exact ⟨_, _, seed_count c.cpu, run, done⟩

end Crypto.BlsFpPow.RISCV64.Standard
