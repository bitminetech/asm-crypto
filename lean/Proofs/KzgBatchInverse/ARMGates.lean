import Proofs.KzgBatchInverse.ARMGate
import Proofs.KzgBatchInverse.ARMCallTrace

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


structure Passed (c : Context) (i off : Nat) (s t : State) (es : List (InstructionObservation)) : Prop where
  path : c.Path s es t
  regs : Cursor c i off t
  mem : view t = view s

variable {c d : Context} {s t : State} {i : Nat}

theorem Cursor.front_public (h : Cursor c i 76 s) (g : Cursor d i 76 t) (same : Public c d) :
    decodedEvents gate s = decodedEvents gate t ∧ (decodedEvents gate s).length ≤ 2 := by
  have pc : s.pc = t.pc := by rw [h.pc,g.pc,same.base]
  rw [gate_bytes.1]
  have sp : s.sp = t.sp := by rw [h.stack,g.stack,same.stack]
  have idx : s.readReg .W64 .x22 = t.readReg .W64 .x22 := h.index.trans g.index.symm
  have cnt : s.readReg .W64 .x21 = t.readReg .W64 .x21 := h.count.trans ((congrArg (fun r : Request => BitVec.ofNat 64 r.count) same.req).trans g.count.symm)
  simp (config := {decide := true}) [decodedEvents,instructionObservation,dataAccesses,emptyGate,
    execInstWithSvc,execAddSubShift,State.advancePC,State.setPC,State.writeReg,State.writeReg64,
    State.setPState,evalAddSub,idx,cnt,pc,sp]
  all_goals split <;> simp

theorem Cursor.front_step (h : Cursor c i 76 s) :
    Passed c i (if s.readReg64 .x22 < s.readReg64 .x21 then 84 else 188) s (runDecoded gate s) (decodedEvents gate s) := by
  have path : c.Path s (decodedEvents gate s) (runDecoded gate s) :=
    segment fragments.gateOK h.pc h.ready.code (by rw [end_effect];exact h.live)
  have eq : (runDecoded gate s).mem = s.mem := by rw [end_effect];rfl
  have active := h.active.same path eq
  refine ⟨path,⟨?_,active,?_⟩,eq⟩
  · rw [end_effect]
    exact ⟨h.live,h.stack,h.dest,h.source,h.count,h.index⟩
  · rw [end_effect]
    simp only [State.setPC,State.setPState,h.pc,BitVec.add_assoc]
    split <;> rfl

theorem Cursor.front_more (h : Cursor c i 76 s) (hi : i < c.req.count) :
    Passed c i 84 s (runDecoded gate s) (decodedEvents gate s) := by
  simpa only [if_pos (h.before hi)] using h.front_step

theorem Cursor.front_end (h : Cursor c i 76 s) (hi : i = c.req.count) :
    Passed c i 188 s (runDecoded gate s) (decodedEvents gate s) := by
  simpa only [if_neg (h.boundary hi)] using h.front_step

theorem Cursor.back_public (h : Cursor c i 200 s) (g : Cursor d i 200 t) (same : Public c d) :
    decodedEvents backGate s = decodedEvents backGate t ∧ (decodedEvents backGate s).length ≤ 2 := by
  have pc : s.pc = t.pc := by rw [h.pc,g.pc,same.base]
  rw [gate_bytes.2]
  have sp : s.sp = t.sp := by rw [h.stack,g.stack,same.stack]
  have idx : s.readReg .W64 .x22 = t.readReg .W64 .x22 := h.index.trans g.index.symm
  have cnt : s.readReg .W64 .x21 = t.readReg .W64 .x21 := h.count.trans ((congrArg (fun r : Request => BitVec.ofNat 64 r.count) same.req).trans g.count.symm)
  simp (config := {decide := true}) [decodedEvents,instructionObservation,dataAccesses,emptyGate,
    execInstWithSvc,execAddSubShift,State.advancePC,State.setPC,State.writeReg,State.writeReg64,
    State.setPState,evalAddSub,idx,cnt,pc,sp]
  all_goals split <;> simp

theorem Cursor.back_step (h : Cursor c i 200 s) :
    Passed c i (if s.readReg64 .x22 = 0#64 then 340 else 204) s (runDecoded backGate s) (decodedEvents backGate s) := by
  have path : c.Path s (decodedEvents backGate s) (runDecoded backGate s) :=
    segment fragments.backGateOK h.pc h.ready.code (by rw [back_effect];exact h.live)
  have eq : (runDecoded backGate s).mem = s.mem := by rw [back_effect];rfl
  have active := h.active.same path eq
  refine ⟨path,⟨?_,active,?_⟩,eq⟩
  · rw [back_effect]
    exact ⟨h.live,h.stack,h.dest,h.source,h.count,h.index⟩
  · rw [back_effect]
    simp only [State.setPC,State.setPState,h.pc,BitVec.add_assoc]
    split <;> rfl

theorem Cursor.back_more (h : Cursor c (i+1) 200 s) (hi : i < c.req.count) :
    Passed c (i+1) 204 s (runDecoded backGate s) (decodedEvents backGate s) := by
  simpa only [if_neg (h.nonempty hi)] using h.back_step

theorem Cursor.back_end (h : Cursor c 0 200 s) :
    Passed c 0 340 s (runDecoded backGate s) (decodedEvents backGate s) := by
  have zero : s.readReg64 .x22 = 0#64 := h.index
  simpa only [if_pos zero] using h.back_step

end Crypto.Kzg.BatchInverse.ARM64
