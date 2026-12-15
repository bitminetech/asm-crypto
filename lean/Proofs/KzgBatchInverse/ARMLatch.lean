import Proofs.KzgBatchInverse.ARMGates

namespace Crypto.Kzg.BatchInverse.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)



theorem jump_checked : checkStraightLine wrapper 336 backJump = true := by decide +kernel

variable {c d : Context} {s t : State} {i : Nat}

theorem Cursor.increment_public (h : Cursor c i 180 s) (g : Cursor d i 180 t) (same : Public c d) :
    decodedEvents forwardStep s = decodedEvents forwardStep t ∧ (decodedEvents forwardStep s).length ≤ 2 := by
  have pc : s.pc = t.pc := by rw [h.pc,g.pc,same.base]
  rw [step_bytes.1]
  have sp : s.sp = t.sp := by rw [h.stack,g.stack,same.stack]
  simp (config := {decide := true}) [decodedEvents,instructionObservation,dataAccesses,
    execInstWithSvc,execAddSubImm,evalAddSub,State.advancePC,State.setPC,State.writeReg,
    State.writeReg64,RegFile.write,sp,pc]

theorem Cursor.increment (h : Cursor c i 180 s) :
    Passed c (i+1) 76 s (runDecoded forwardStep s) (decodedEvents forwardStep s) := by
  have path : c.Path s (decodedEvents forwardStep s) (runDecoded forwardStep s) :=
    segment (fragments.forwardStepOK) h.pc h.ready.code (by rw [(step_effect s).1];exact h.live)
  have eq : (runDecoded forwardStep s).mem = s.mem := by rw [(step_effect s).1];rfl
  refine ⟨path,⟨?_,h.active.same path eq,?_⟩,eq⟩
  · rw [(step_effect s).1]
    refine ⟨h.live,h.stack,h.dest,h.source,h.count,?_⟩
    change s.readReg64 .x22 + 1#64 = _
    rw [h.index,BitVec.ofNat_add]
  · rw [(step_effect s).1]
    change s.pc - 104#64 = _
    rw [h.pc]
    rw [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl

private theorem single_branch (s : State) (offset : BitVec 64) :
    decodedEvents [.b offset] s =
      [InstructionObservation.mk s.pc (runDecoded [.b offset] s).pc s.sp (runDecoded [.b offset] s).sp []] :=
  rfl

theorem Cursor.repeatBack_public (h : Cursor c i 336 s) (g : Cursor d i 336 t) (same : Public c d) :
    decodedEvents backJump s = decodedEvents backJump t ∧ (decodedEvents backJump s).length ≤ 2 := by
  have pc : s.pc = t.pc := by rw [h.pc,g.pc,same.base]
  have sp : s.sp = t.sp := by rw [h.stack,g.stack,same.stack]
  rw [step_bytes.2.1,single_branch,single_branch,← step_bytes.2.1,(step_effect s).2,(step_effect t).2]
  simp [State.setPC,pc,sp]

theorem Cursor.repeatBack (h : Cursor c i 336 s) :
    Passed c i 200 s (runDecoded backJump s) (decodedEvents backJump s) := by
  have path : c.Path s (decodedEvents backJump s) (runDecoded backJump s) :=
    segment (jump_checked) h.pc h.ready.code (by rw [(step_effect s).2];exact h.live)
  have eq : (runDecoded backJump s).mem = s.mem := by rw [(step_effect s).2];rfl
  refine ⟨path,⟨?_,h.active.same path eq,?_⟩,eq⟩
  · rw [(step_effect s).2]
    exact ⟨h.live,h.stack,h.dest,h.source,h.count,h.index⟩
  · rw [(step_effect s).2]
    change s.pc - 136#64 = _
    rw [h.pc]
    rw [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl

end Crypto.Kzg.BatchInverse.ARM64
