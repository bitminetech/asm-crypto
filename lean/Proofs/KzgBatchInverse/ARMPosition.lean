import Proofs.KzgBatchInverse.ARMCuts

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




variable {c d : Context} {s t : State} {i : Nat}

theorem Cursor.findFront_public (h : Cursor c i 84 s) (g : Cursor d i 84 t) (same : Public c d) :
    decodedEvents (addresses .x9) s = decodedEvents (addresses .x9) t ∧ (decodedEvents (addresses .x9) s).length ≤ 4 := by
  have pc : s.pc = t.pc := by rw [h.pc,g.pc,same.base]
  have sp : s.sp = t.sp := by rw [h.stack,g.stack,same.stack]
  simp (config := {decide := true}) [addresses,decodedEvents,instructionObservation,dataAccesses,
    execInstWithSvc,execAddSubShift,evalAddSub,State.advancePC,State.setPC,State.writeReg,
    State.writeReg64,RegFile.write,sp,pc]

theorem Cursor.findFront (h : Cursor c i 84 s) :
    Passed c i 92 s (runDecoded (addresses .x9) s) (decodedEvents (addresses .x9) s) ∧
    (runDecoded (addresses .x9) s).readReg64 .x23 = (slot c.req.source i).base ∧
    (runDecoded (addresses .x9) s).readReg64 .x9 = (slot c.req.dest i).base := by
  have eff := address_effect s .x9 (.inl rfl)
  have path : c.Path s (decodedEvents (addresses .x9) s) (runDecoded (addresses .x9) s) :=
    segment addressStart_checked h.pc h.ready.code (by rw [eff];exact h.live)
  have mem : view (runDecoded (addresses .x9) s) = view s := by rw [eff];rfl
  refine ⟨⟨path,⟨?_,h.active.same path mem,?_⟩,mem⟩,⟨?_,?_⟩⟩
  · rw [eff];exact ⟨h.live,h.stack,h.dest,h.source,h.count,h.index⟩
  · rw [eff];change s.pc + 8#64 = _;rw [h.pc,BitVec.add_assoc];rfl
  · rw [eff]
    change s.readReg64 .x20 + (s.readReg64 .x22 <<< 5) = _
    rw [h.source,h.index,scaled];rfl
  · rw [eff]
    change s.readReg64 .x19 + (s.readReg64 .x22 <<< 5) = _
    rw [h.dest,h.index,scaled];rfl

theorem Cursor.decrease_public (h : Cursor c (i+1) 204 s) (g : Cursor d (i+1) 204 t) (same : Public c d) :
    decodedEvents retreat s = decodedEvents retreat t ∧ (decodedEvents retreat s).length ≤ 4 := by
  have pc : s.pc = t.pc := by rw [h.pc,g.pc,same.base]
  have sp : s.sp = t.sp := by rw [h.stack,g.stack,same.stack]
  simp (config := {decide := true}) [retreat,decodedEvents,instructionObservation,dataAccesses,
    execInstWithSvc,execAddSubImm,evalAddSub,State.advancePC,State.setPC,State.writeReg,
    State.writeReg64,RegFile.write,sp,pc]

theorem Cursor.decrease (h : Cursor c (i+1) 204 s) :
    Passed c i 208 s (runDecoded retreat s) (decodedEvents retreat s) := by
  have eff := retreat_effect s
  have path : c.Path s (decodedEvents retreat s) (runDecoded retreat s) :=
    segment retreat_checked h.pc h.ready.code (by rw [eff];exact h.live)
  have mem : view (runDecoded retreat s) = view s := by rw [eff];rfl
  refine ⟨path,⟨?_,h.active.same path mem,?_⟩,mem⟩
  · rw [eff]
    refine ⟨h.live,h.stack,h.dest,h.source,h.count,?_⟩
    change s.readReg64 .x22 - 1#64 = _
    rw [h.index,BitVec.ofNat_add,BitVec.add_sub_cancel]
  · rw [eff];change s.pc + 4#64 = _;rw [h.pc,BitVec.add_assoc];rfl

theorem Cursor.findBack_public (h : Cursor c i 208 s) (g : Cursor d i 208 t) (same : Public c d) :
    decodedEvents (addresses .x24) s = decodedEvents (addresses .x24) t ∧ (decodedEvents (addresses .x24) s).length ≤ 4 := by
  have pc : s.pc = t.pc := by rw [h.pc,g.pc,same.base]
  have sp : s.sp = t.sp := by rw [h.stack,g.stack,same.stack]
  simp (config := {decide := true}) [addresses,decodedEvents,instructionObservation,dataAccesses,
    execInstWithSvc,execAddSubShift,evalAddSub,State.advancePC,State.setPC,State.writeReg,
    State.writeReg64,RegFile.write,sp,pc]

theorem Cursor.findBack (h : Cursor c i 208 s) :
    Passed c i 216 s (runDecoded (addresses .x24) s) (decodedEvents (addresses .x24) s) ∧
    Addressed c i (runDecoded (addresses .x24) s) := by
  have eff := address_effect s .x24 (.inr rfl)
  have path : c.Path s (decodedEvents (addresses .x24) s) (runDecoded (addresses .x24) s) :=
    segment addressEnd_checked h.pc h.ready.code (by rw [eff];exact h.live)
  have mem : view (runDecoded (addresses .x24) s) = view s := by rw [eff];rfl
  refine ⟨⟨path,⟨?_,h.active.same path mem,?_⟩,mem⟩,⟨?_,?_⟩⟩
  · rw [eff];exact ⟨h.live,h.stack,h.dest,h.source,h.count,h.index⟩
  · rw [eff];change s.pc + 8#64 = _;rw [h.pc,BitVec.add_assoc];rfl
  · rw [eff]
    change s.readReg64 .x20 + (s.readReg64 .x22 <<< 5) = _
    rw [h.source,h.index,scaled];rfl
  · rw [eff]
    change s.readReg64 .x19 + (s.readReg64 .x22 <<< 5) = _
    rw [h.dest,h.index,scaled];rfl

end Crypto.Kzg.BatchInverse.ARM64
