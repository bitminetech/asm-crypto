import Proofs.BlsG2InSubgroup.ARMCursor

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5500000

namespace Crypto.BlsG2InSubgroup.ARM64
open Arm64 (Instr State Reg)
open Crypto.BlsG2InSubgroupImage
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305 (Word)

open Arm64
open Crypto.ARM64.Imported (dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents_append enteredState save_code_events
  restore_code_events enter_code decodedEvents_length)
open Crypto.Poly1305.ARM64 (run_append)

structure Same (s t : State) : Prop where
  stack : s.sp = t.sp
  src : s.readReg64 .x0 = t.readReg64 .x0
  flag : s.readReg64 .x1 = t.readReg64 .x1
  link : s.readReg64 .lr = t.readReg64 .lr

variable {base : Word} {c d : Invocation base} {s t : State} {e f : Trace}

theorem Same.loc_eq {a b : State} (h : Same a b) : loc a = loc b := by
  simp only [loc,h.src,h.stack]

theorem start_public (same : Same c.cpu d.cpu) :
    decodedEvents start c.cpu = decodedEvents start d.cpu := by
  unfold start
  rw [decodedEvents_append,decodedEvents_append,save_code_events _ _ c.aligned c.frame_aligned c.saves,
    save_code_events _ _ d.aligned d.frame_aligned d.saves,enter_code _ _ c.aligned c.frame_aligned c.saves,
    enter_code _ _ d.aligned d.frame_aligned d.saves]
  simp (config := {decide := true}) [c.pc,d.pc,same.stack,decodedEvents,instructionObservation,dataAccesses,
    savePointers,execInstWithSvc,execAddSubImm,evalAddSub,execLogicalShift,evalLogical,shiftVal,shift64,State.readReg,State.readReg64,
    State.writeReg,State.writeReg64,State.advancePC,RegFile.write,enteredState]

theorem Stage.public {n : Site} (a : Stage c n s e) (b : Stage d n t f) (same : Same c.cpu d.cpu) :
    Public (op n).callee s t := by
  refine public_args (a.nested.pc.trans b.nested.pc.symm) ?_ (a.link.trans b.link.symm) a.args ?_
  · rw [a.nested.sp,b.nested.sp,same.stack]
  · rw [same.loc_eq];exact b.args

#print axioms start_public
end Crypto.BlsG2InSubgroup.ARM64
