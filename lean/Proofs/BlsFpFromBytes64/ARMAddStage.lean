import Proofs.BlsFpFromBytes64.ARMCallProjection
import Proofs.BlsFpFromBytes64.ARMMulGeometry

namespace Crypto.BlsFpFromBytes64.ARM64

open Arm64
open Crypto.Baseline Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Mul (FieldWrite)
open Crypto.Poly1305.ARM64 (Replay call_state fragment_replay checkStraightLine checkStraightLine_permitted)
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.BlsFpAdd.ARM64.Standard (entryMoves prefix_effect fullCode)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_perm)

def sumResultState (s : State) : State := runDecoded fullCode (entered .sum s)

structure SumOperands (initial current : State) : Prop where
  left : (readWords current.mem (intermediate initial).base).value < modulus
  right : (readWords current.mem (low initial).base).value < modulus

structure SumFinished {base : Word} (c : Invocation base) (s t : State) : Prop where
  value : (readWords t.mem (output c.cpu).base).value =
    ((readWords s.mem (intermediate c.cpu).base).value + (readWords s.mem (low c.cpu).base).value) % modulus
  memory : ∀ p, ¬(output c.cpu).Contains p → t.mem.cells p = s.mem.cells p
  stack : t.sp = (low c.cpu).base
  pc : t.pc = base + 168#64
  live : t.status = .Running
  context : Context c.cpu t
  status : t.readReg64 .x0 = 0

def SumTrace (base : Word) (s : State) (events : List InstructionObservation) : Prop :=
  ∃ front child, DispatchTrace base .sum s front ∧
    Replay (imageAt base .add) (entered .sum s) fullCode child (sumResultState s) ∧
    events = front ++ child

private theorem checked_add :
    checkStraightLine BlsFpAdd.ARM64.Standard.program 0 fullCode = true := by decide +kernel

theorem intermediate_address (s : State) :
    (intermediate s).base = (low s).base + 96#64 := by
  simpa [MulSite.target, MulSite.targetOffset, intermediate] using mul_target_address .low s

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6500000 in
theorem run_addition {base : Word} (c : Invocation base) (s : State)
    (ptrs : Pointers c.cpu s) (pc : s.pc = base + 152#64) (live : s.status = .Running)
    (ctx : Context c.cpu s) (loaded : ∀ im, (imageAt base im).CodeLoaded s.mem)
    (canonical : SumOperands c.cpu s) :
    ∃ events, LinkedExecution (imageAt base) s events (sumResultState s) ∧
      SumFinished c s (sumResultState s) ∧ SumTrace base s events := by
  let entry := entered .sum s
  let out := sumResultState s
  have args := prepare_arguments .sum base s pc
  have place := entered_addresses .sum pc
  have atTarget : entry.pc = addBase base := place.1
  have atRet : entry.readReg64 .lr = base + 168#64 := place.2
  have sameMem : entry.mem = s.mem := by simpa only [entered, Stage.branch, call_state] using args.mem
  have sp : entry.sp = (low c.cpu).base := by simpa only [entered, Stage.branch, call_state] using args.stack.trans ptrs.localStack
  have entryLive : entry.status = .Running := by simpa only [entered, Stage.branch, call_state] using args.live.trans live
  have r0 : entry.readReg64 .x0 = (intermediate c.cpu).base := by
    change (entered .sum s).readReg64 (.gpr 0) = _
    rw [entered_keeps_reg .sum s 0 (by decide), intermediate_address]
    simpa only [stateArgs, Stage.values, ptrs.localStack] using args.output
  have r1 : entry.readReg64 .x1 = (low c.cpu).base := by
    change (entered .sum s).readReg64 (.gpr 1) = _
    rw [entered_keeps_reg .sum s 1 (by decide)]
    exact args.first.trans ptrs.localStack
  have r2 : entry.readReg64 .x2 = (output c.cpu).base := by
    change (entered .sum s).readReg64 (.gpr 2) = _
    rw [entered_keeps_reg .sum s 2 (by decide)]
    exact args.second.trans ptrs.result
  let core := runDecoded entryMoves entry
  obtain ⟨coreOut, coreA, coreB, _, coreMem, _, _, corePC⟩ := prefix_effect entry
  have table : BlsFpAdd.ARM64.Standard.constantAddr core = (tableRegion base .addModulus).base := by
    change BlsFpAdd.ARM64.Standard.constantAddr (runDecoded entryMoves entry) = _
    rw [BlsFpAdd.ARM64.Standard.constantAddr, corePC, atTarget, BitVec.add_assoc]
    congr 1
  have modMatch := (ctx.table_words c .addModulus (by change 48 ≤ 48; decide)).trans c.addModulus
  have middleRead (p : Word) (hit : (intermediate c.cpu).Contains p) := c.stackRead p
    (regionSlice_inside _ _ _ c.stackValid (by change 128 + 48 ≤ 272; decide) p hit)
  have lowRead (p : Word) (hit : (low c.cpu).Contains p) := c.stackRead p
    (regionSlice_inside _ _ _ c.stackValid (by change 32 + 48 ≤ 272; decide) p hit)
  have ops : BlsFpAdd.ARM64.Standard.Operands core := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      simp only [core, coreMem, sameMem, coreA, r0]
      exact ctx.read (caller_region_read _ _ (intermediate_valid c) middleRead _ _
        (by have := i.isLt; change _ ≤ 48; omega))
    · intro i
      simp only [core, coreMem, sameMem, coreB, r1]
      exact ctx.read (caller_region_read _ _ (low_valid c) lowRead _ _
        (by have := i.isLt; change _ ≤ 48; omega))
    · intro i
      rw [table]
      simp only [core, coreMem, sameMem]
      exact ctx.read (caller_region_read _ _ (c.tableValid .addModulus) (c.tableRead .addModulus) _ _
        (by have := i.isLt; change _ ≤ 48; omega))
    · rw [table]
      simp only [core, coreMem, sameMem]
      exact modMatch
    · intro i
      simp only [core, coreMem, sameMem, coreOut, r2]
      exact ctx.write (caller_region_write _ _ c.outputValid c.outputWrite _ _
        (by have := i.isLt; change _ ≤ 48; omega))
    · simp only [core, coreMem, sameMem, coreA, r0]
      exact canonical.left
    · simp only [core, coreMem, sameMem, coreB, r1]
      exact canonical.right
  obtain ⟨mem, returned, stack, alive, ok⟩ := BlsFpAdd.ARM64.Standard.entry_serial entry ops
  have outLive : out.status = .Running := alive.trans entryLive
  have outSP : out.sp = (low c.cpu).base := stack.trans sp
  have outPC : out.pc = base + 168#64 := returned.trans atRet
  let words := BlsFpAdd.addResidues (readWords s.mem (intermediate c.cpu).base) (readWords s.mem (low c.cpu).base)
  have result : out.mem = BlsFpNeg.ARM64.writeWords s.mem (output c.cpu).base words := by
    change out.mem = _ at mem
    rwa [sameMem, r0, r1, r2] at mem
  have stored : FieldWrite s.mem out.mem (output c.cpu).base words := by
    rw [result]
    exact FieldWrite.of_store _ _ _ c.outputValid
  have preserves : Context c.cpu out := by
    constructor
    · intro p
      rw [result, BlsFpNeg.ARM64.writeWords, writeWords_perm]
      exact ctx.perm p
    · intro p n grant
      rw [result, BlsFpNeg.ARM64.writeWords]
      exact writeWords_canRead _ _ _ _ _ _ (ctx.readable p n grant)
    · intro p a b
      exact (stored.outside p a).trans (ctx.cells p a b)
  obtain ⟨_, dispatch, beforeTrace⟩ := stage_dispatch .sum pc live (loaded .wrapper)
  have atEntry := dispatch.keeps_code (loaded .add)
  obtain ⟨_, addition⟩ := fragment_replay checked_add (by simpa using atTarget) atEntry outLive
  have body := replay_linked (imageAt := imageAt base) (routine := Image.add)
    addition (checkStraightLine_permitted checked_add)
  have numeric := BlsFpAdd.residues_reference _ _ canonical.left canonical.right
  rw [BlsFpAdd.reference, Crypto.BlsFpNeg.ofLE_words, Crypto.BlsFpNeg.ofLE_words] at numeric
  exact ⟨_, dispatch.append body, ⟨(congrArg Crypto.BlsFpNeg.Words.value stored.result).trans numeric,
    stored.outside, outSP, outPC, outLive, preserves, ok⟩, ⟨_, _, beforeTrace, addition, rfl⟩⟩

end Crypto.BlsFpFromBytes64.ARM64
