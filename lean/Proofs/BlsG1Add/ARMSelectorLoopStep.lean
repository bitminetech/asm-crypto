import Proofs.BlsG1Add.ARMSelectPairTrace
import Proofs.ARM64.ImportedTraceRelation

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.BlsG1Add.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.BlsG1Double.ARM64 (observation)

def branchTail : List Arm64.Instr := [decrement, repeatSelection]

def nextSelectionPC (pc counter : Word) : Word :=
  if counter = 1#64 then pc + 8#64 else pc - 72#64

theorem decrement_state (s : State) :
    execute decrement s = (s.writeReg64 .x12 (s.readReg64 .x12 - 1#64)).advancePC := by
  have exactSub (x : Word) : (Arm64.AddWithCarry64 x 18446744073709551614#64 true).1 = x - 1#64 := by
    have same : BitVec.setWidth 64 (1#65 + ((18446744073709551614#65) +
        BitVec.setWidth 65 x)) = x - 1#64 := by
      rw [BitVec.sub_eq_add_neg]
      bv_decide
    simp [Arm64.AddWithCarry64, same]
  simp [execute, decrement, Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg, exactSub]

theorem branch_state (s : State) :
    execute repeatSelection s =
      s.setPC (if s.readReg64 .x12 = 0#64 then s.pc + 4#64 else s.pc - 76#64) := by
  by_cases zero : s.readReg64 .x12 = 0#64
  all_goals simp [execute, repeatSelection, Arm64.execInstWithSvc, Arm64.State.readReg,
    Arm64.State.advancePC, BitVec.sub_eq_add_neg, zero] <;> rfl

theorem branch_tail (s : State) :
    runDecoded branchTail s =
      (s.writeReg64 .x12 (s.readReg64 .x12 - 1#64)).setPC (nextSelectionPC s.pc (s.readReg64 .x12)) := by
  change execute repeatSelection (execute decrement s) = _
  rw [branch_state, decrement_state]
  have counter (x : Word) : x + 18446744073709551615#64 = 0#64 ↔ x = 1#64 := by bv_decide
  simp [nextSelectionPC, Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.RegFile.read,
    Arm64.RegFile.write, Arm64.State.advancePC, Arm64.State.setPC, BitVec.sub_eq_add_neg,
    BitVec.add_assoc, counter]

theorem branch_trace (s : State) :
    decodedEvents branchTail s =
      [observation s.pc s.sp [], ⟨s.pc+4#64, nextSelectionPC s.pc (s.readReg64 .x12), s.sp, s.sp, []⟩] := by
  have tail := congrArg State.pc (branch_tail s)
  simp only [branchTail, decodedEvents] at tail ⊢
  rw [instructionObservation, instructionObservation]
  simp only [dataAccesses]
  have decr := decrement_state s
  have next : (execute decrement s).pc = s.pc+4#64 := by rw [decr]; rfl
  have stack : (execute decrement s).sp = s.sp := by rw [decr]; rfl
  change ([⟨s.pc, (execute decrement s).pc, s.sp, (execute decrement s).sp, []⟩,
    ⟨(execute decrement s).pc, _, (execute decrement s).sp,
      (execute repeatSelection (execute decrement s)).sp, []⟩] : List InstructionObservation) = _
  have stack' : (execute repeatSelection (execute decrement s)).sp = s.sp := by rw [branch_state]; exact stack
  rw [next, stack, stack']
  exact congrArg (fun p => [observation s.pc s.sp [], ⟨s.pc+4#64,p,s.sp,s.sp,[]⟩]) tail

theorem iteration_trace (s : State)
    (first : PairReads s.mem (originalFirst s)) (second : PairReads s.mem (originalSecond s))
    (gen : PairReads s.mem (generalCandidate s)) (dbl : PairReads s.mem (doubleCandidate s))
    (inf : PairReads s.mem (infinityCandidate s)) (target : PairWrites s.mem (destination s)) :
    decodedEvents selectionIteration s = pairEvents s ++
      [observation (s.pc+72#64) s.sp [],
       ⟨s.pc+76#64, if s.readReg64 .x12 = 1#64 then s.pc+80#64 else s.pc, s.sp,s.sp,[]⟩] := by
  have pair := pair_effect s first second gen dbl inf target
  change decodedEvents (selectionPair ++ branchTail) s = _
  rw [decodedEvents_append, pair_trace s first second gen dbl inf target,
    branch_trace, pair.pc, pair.sp, pair.counter]
  simp [nextSelectionPC, BitVec.add_assoc, BitVec.add_sub_cancel]

end Crypto.BlsG1Add.ARM64
