import Proofs.BlsG1Add.ARMStandardSerial
import Proofs.BlsG1Add.ARMStandardFrontTrace
import Proofs.BlsG1Add.ARMStandardSelectorTrace

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 7000000

namespace Crypto.BlsG1Add.Standard.ARM64

open Crypto.BlsG1Add
open Crypto.BlsG1Add.ARM64
open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (releaseLocals release_locals addImm)
open Crypto.HMACSHA256.ARM64 (decodedEvents frameReturnEvents restore_code_events restoreCode)
open Crypto.BlsG1Double.ARM64 (observation observed)
open Crypto.ChaCha20.ARM64 (execute)

def finishEvents (pc sp link : Word) : List InstructionObservation :=
  observation pc sp [] :: ⟨pc+4#64,pc+8#64,sp,sp+720#64,[]⟩ ::
    frameReturnEvents (pc+8#64) (sp+720#64) 96#64 link

private theorem release_event (s : State) :
    instructionObservation (addImm .sp .sp 720#12) s = ⟨s.pc,s.pc+4#64,s.sp,s.sp+720#64,[]⟩ := by
  simp [instructionObservation, dataAccesses, addImm, Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.advancePC, addWithCarry64_add]

theorem finish_trace {base : Word} (c : Invocation base) {s : State}
    (ready : CanReturn c s) :
    decodedEvents release s = finishEvents (base+616#64) (layout c.cpu).work (c.cpu.readReg64 .lr) := by
  let done := statusSet s
  let restored := releaseLocals done 720#12
  have frame : restored.sp = c.cpu.sp-96#64 := by
    change s.sp+720#64 = _
    rw [ready.stack, layout]
    bv_omega
  have aligned : restored.spAligned = true := by
    change (restored.sp &&& 15#64 == 0#64) = true
    rw [frame]
    exact beq_iff_eq.mpr (aligned_sub _ 96#64 (beq_iff_eq.mp c.aligned) (by decide))
  have readable (j : Fin 12) : restored.mem.canRead (restored.sp+BitVec.ofNat 64 (8*(Fin.val j))) 8 = true := by
    rw [frame]
    change s.mem.canRead (c.cpu.sp-96#64+BitVec.ofNat 64 (8*(Fin.val j))) 8 = true
    apply ready.ctx.readable
    exact caller_region_read _ _ (saved_valid c) (fun p h => c.readStack p (saved_inside c p h)) _ _
      (by change _ ≤ 96; have := j.isLt; omega)
  have link : restored.mem.read64 (restored.sp+8#64) = c.cpu.readReg64 .lr := by
    have walk := Crypto.HMACSHA256.ARM64.return_code restored 96#64 aligned readable
    have code : finished s = runDecoded (restoreCode 96#64) restored := by
      unfold finished release
      change runDecoded (restoreCode 96#64) (execute (addImm .sp .sp 720#12) done) = _
      rw [release_locals]
    have returned := (finish_result c ready).1.returns
    rw [code, walk] at returned
    exact returned
  have statusEvent : instructionObservation (.moveWide .W64 .MOVZ .x0 0#16 0) s =
      observation s.pc s.sp [] := rfl
  change instructionObservation (.moveWide .W64 .MOVZ .x0 0#16 0) s ::
    instructionObservation (addImm .sp .sp 720#12) done ::
      decodedEvents (restoreCode 96#64) (execute (addImm .sp .sp 720#12) done) = _
  rw [statusEvent, release_event, release_locals]
  change _ :: _ :: decodedEvents (restoreCode 96#64) restored = _
  rw [restore_code_events _ _ aligned readable, link]
  have donePC : done.pc = s.pc+4#64 := rfl
  have doneSP : done.sp = s.sp := rfl
  have restoredPC : restored.pc = s.pc+8#64 := by
    change s.pc+4#64+4#64 = _
    rw [BitVec.add_assoc]
    rfl
  have restoredSP : restored.sp = s.sp+720#64 := rfl
  rw [donePC, doneSP, restoredPC, restoredSP, ready.pc, ready.stack, finishEvents]
  simp only [BitVec.add_assoc]
  rfl

theorem serial_public {base : Word} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    {s t : State} {left right : List InstructionObservation}
    (trA : SerialTranscript base a.cpu s left) (trB : SerialTranscript base b.cpu t right) :
    left = right := by
  obtain ⟨startA, tailA, _, frontA, selA, copyA, retA, traceA, atA, selectA, _, writeA, ⟨parentA, sameA, copyReadyA, readyA⟩, stepA, rfl⟩ := trA.parts
  obtain ⟨startB, tailB, _, frontB, selB, copyB, retB, traceB, atB, selectB, _, writeB, ⟨parentB, sameB, copyReadyB, readyB⟩, stepB, rfl⟩ := trB.parts
  have front := front_public a b same traceA traceB
  have sameSelector : SelectorPublic startA startB := by
    refine ⟨atA.pc.trans atB.pc.symm, atA.sp.trans ((congrArg Layout.work same.layout).trans atB.sp.symm),
      atA.args.first.trans ((congrArg Layout.first same.layout).trans atB.args.first.symm),
      atA.args.second.trans ((congrArg Layout.second same.layout).trans atB.args.second.symm),
      atA.args.dst.trans ((congrArg (fun l : Layout => l.work+576#64) same.layout).trans atB.args.dst.symm),
      atA.args.work.trans ((congrArg Layout.work same.layout).trans atB.args.work.symm), atA.lr.trans atB.lr.symm⟩
  have select := selector_public sameSelector selectA selectB
  rw [front,select,writeA.decoded_events,writeB.decoded_events,result_copy_trace copyReadyA,result_copy_trace copyReadyB,stepA.decoded_events, stepB.decoded_events, finish_trace parentA readyA, finish_trace parentB readyB,
    sameA, sameB, same.layout, same.link]

end Crypto.BlsG1Add.Standard.ARM64
