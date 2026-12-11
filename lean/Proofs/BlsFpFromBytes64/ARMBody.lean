import Proofs.BlsFpFromBytes64.ARMMulStage
import Proofs.BlsFpFromBytes64.ARMAddStage

namespace Crypto.BlsFpFromBytes64.ARM64

open Arm64
open Crypto.Baseline Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Mul (read_field_agree)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside)

def afterLow (s : State) : State := mulResultState .low (initialized s)
def afterHigh (s : State) : State := mulResultState .high (afterLow s)
def afterSum (s : State) : State := sumResultState (afterHigh s)

structure BodyFinished {base : Word} (c : Invocation base) (s : State) : Prop where
  value : (readWords s.mem (output c.cpu).base).value = representative (reference (inputAt c.cpu.mem (input c.cpu).base))
  saved : ∀ p, (saved c.cpu).Contains p → s.mem.cells p = (frameMem c.cpu 96#64).cells p
  stack : s.sp = (low c.cpu).base
  pc : s.pc = base + 168#64
  live : s.status = .Running
  context : Context c.cpu s
  status : s.readReg64 .x0 = 0

def BodyTrace (base : Word) (s : State) (events : List InstructionObservation) : Prop :=
  ∃ init low high sum, InitTrace base s init ∧ MulTrace base .low (initialized s) low ∧
    MulTrace base .high (afterLow s) high ∧ SumTrace base (afterHigh s) sum ∧
    Pointers s (afterLow s) ∧ Pointers s (afterHigh s) ∧
    (afterLow s).pc = base + 136#64 ∧ (afterHigh s).pc = base + 152#64 ∧ events = ((init ++ low) ++ high) ++ sum

private theorem loaded_saved {base : Word} (c : Invocation base) (p : Word) (hit : (saved c.cpu).Contains p) :
    (initialized c.cpu).mem.cells p = (frameMem c.cpu 96#64).cells p := by
  let inputs := regionSlice (stack c.cpu) 32 96
  have valid : inputs.Valid := regionSlice_valid _ _ _ c.stackValid (by change 32 + 96 ≤ 272; decide)
  have separated : inputs.Disjoint (saved c.cpu) :=
    regionSlices_disjoint _ _ _ _ _ c.stackValid (by decide) (by change 176 + 96 ≤ 272; decide)
  have outside : 8 * 12 ≤ (p - (low c.cpu).base).toNat :=
    caller_outside_delta inputs valid p (fun touch => separated p ⟨touch, hit⟩)
  rw [(initialized_facts c).memory, loadingMemory]
  exact writeWords_outside _ _ _ 12 _ outside

private theorem mul_keeps_saved {base : Word} (c : Invocation base) (i : MulSite) {s t : State}
    (mul : MulFinished c i s t) (p : Word) (savedMem : (saved c.cpu).Contains p) :
    t.mem.cells p = s.mem.cells p := by
  have apartTarget : (i.target c.cpu).Disjoint (saved c.cpu) :=
    regionSlices_disjoint _ _ _ _ _ c.stackValid
      (by change i.targetOffset + 48 ≤ 176; cases i <;> decide)
      (by change 176 + 96 ≤ 272; decide)
  have apartSpill : (mulStack c.cpu).Disjoint (saved c.cpu) :=
    regionSlices_disjoint _ _ _ _ _ c.stackValid (by decide) (by change 176 + 96 ≤ 272; decide)
  exact mul.memory p (fun h => apartTarget p ⟨h, savedMem⟩) (fun h => apartSpill p ⟨h, savedMem⟩)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
theorem body_run {base : Word} (c : Invocation base) :
    ∃ events, LinkedExecution (imageAt base) c.cpu events (afterSum c.cpu) ∧
      BodyFinished c (afterSum c.cpu) ∧ BodyTrace base c.cpu events := by
  let ready := initialized c.cpu
  let first := afterLow c.cpu
  let second := afterHigh c.cpu
  let summed := afterSum c.cpu
  have initial := initialized_facts c
  obtain ⟨_, initializedRun, initTrace⟩ := initialized_path c
  have loadedReady im := initializedRun.keeps_code (c.loaded im)
  have readyPC : ready.pc = base + MulSite.low.stage.offset := by
    change ready.pc = base + 116#64
    rw [initial.pc, c.pc]
  obtain ⟨_, firstRun, lowDone, firstTrace⟩ :=
    run_multiply c .low ready initial.pointers readyPC (initial.live.trans c.live) (initialized_context c) loadedReady
  have loadedFirst im := firstRun.keeps_code (loadedReady im)
  have firstPC : first.pc = base + MulSite.high.stage.offset := lowDone.pc
  obtain ⟨_, secondRun, highDone, secondTrace⟩ :=
    run_multiply c .high first lowDone.pointers firstPC lowDone.live lowDone.context loadedFirst
  have leftValue : (readWords ready.mem (low c.cpu).base).value = (lowWords c.cpu.mem (input c.cpu).base).value :=
    congrArg Crypto.BlsFpNeg.Words.value (initialized_operands c).1
  have leftProduct : (readWords first.mem (intermediate c.cpu).base).value =
      BlsFpMul.referenceValue (lowWords c.cpu.mem (input c.cpu).base).value radixSquared := by
    have h := lowDone.value
    change (readWords first.mem (intermediate c.cpu).base).value =
      BlsFpMul.referenceValue (readWords ready.mem (low c.cpu).base).value radixSquared at h
    rwa [leftValue] at h
  have apartHigh : (MulSite.low.target c.cpu).Disjoint (high c.cpu) := by
    have h := regionSlices_disjoint (stack c.cpu) 80 48 128 48 c.stackValid (by decide)
      (by change 128 + 48 ≤ 272; decide)
    exact fun p h' => h p h'.symm
  have rightUnchanged : readWords first.mem (high c.cpu).base = readWords ready.mem (high c.cpu).base := by
    apply read_field_agree _ (high_valid c)
    intro p hit
    exact lowDone.memory p (fun h => apartHigh p ⟨h, hit⟩)
      (fun h => mul_stack_left c .high p ⟨h, hit⟩)
  have rightProduct : (readWords second.mem (low c.cpu).base).value =
      BlsFpMul.referenceValue (highWords c.cpu.mem (input c.cpu).base).value radixCubed := by
    have h := highDone.value
    change (readWords second.mem (low c.cpu).base).value =
      BlsFpMul.referenceValue (readWords first.mem (high c.cpu).base).value radixCubed at h
    rwa [rightUnchanged, (initialized_operands c).2] at h
  have leftUnchanged : readWords second.mem (intermediate c.cpu).base =
      readWords first.mem (intermediate c.cpu).base := by
    apply read_field_agree _ (intermediate_valid c)
    intro p hit
    exact highDone.memory p (fun h => low_intermediate_disjoint c p ⟨h, hit⟩)
      (fun h => mul_stack_target c .low p ⟨h, hit⟩)
  have opr : SumOperands c.cpu second := by
    constructor
    · rw [leftUnchanged, leftProduct]
      exact Nat.mod_lt _ (by decide)
    · rw [rightProduct]
      exact Nat.mod_lt _ (by decide)
  have loadedSecond im := secondRun.keeps_code (loadedFirst im)
  obtain ⟨_, addRun, addDone, sumTrace⟩ :=
    run_addition c second highDone.pointers highDone.pc highDone.live highDone.context loadedSecond opr
  have result : (readWords summed.mem (output c.cpu).base).value =
      representative (reference (inputAt c.cpu.mem (input c.cpu).base)) := by
    change (readWords (sumResultState second).mem (output c.cpu).base).value = _
    rw [addDone.value, leftUnchanged, leftProduct, rightProduct]
    exact words_correct _ _
  have keepSaved (p : Word) (hit : (saved c.cpu).Contains p) :
      summed.mem.cells p = (frameMem c.cpu 96#64).cells p := by
    calc
      summed.mem.cells p = second.mem.cells p :=
        addDone.memory p (fun h => c.stackOutput p ⟨saved_inside c p hit, h⟩)
      _ = first.mem.cells p := mul_keeps_saved c .high highDone p hit
      _ = ready.mem.cells p := mul_keeps_saved c .low lowDone p hit
      _ = (frameMem c.cpu 96#64).cells p := loaded_saved c p hit
  exact ⟨_, ((initializedRun.append firstRun).append secondRun).append addRun,
    ⟨result, keepSaved, addDone.stack, addDone.pc, addDone.live, addDone.context, addDone.status⟩,
    ⟨_, _, _, _, initTrace, firstTrace, secondTrace, sumTrace, lowDone.pointers, highDone.pointers,
      lowDone.pc, highDone.pc, rfl⟩⟩

end Crypto.BlsFpFromBytes64.ARM64
