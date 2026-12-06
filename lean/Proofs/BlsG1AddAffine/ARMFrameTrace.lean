import Proofs.BlsG1AddAffine.ARMReturn
import Proofs.BlsG1Double.ARMTranscriptTrace

set_option autoImplicit false
set_option maxRecDepth 15000

namespace Crypto.BlsG1AddAffine.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (addImm subImm reserveLocals reserve_locals releaseLocals release_locals)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append save_code_events enter_code enteredState
  frameEnterEvents frameReturnEvents restore_code_events restoreCode saveCode frameMem
  read64_eq_of_cells writeWords_word)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.BlsFp12Conjugate.ARM64 (move)

private def event (pc sp : Word) : InstructionObservation := ⟨pc,pc+4#64,sp,sp,[]⟩

def captureEvents (pc sp : Word) : List InstructionObservation :=
  frameEnterEvents pc sp 96#64 ++
    [⟨pc+28#64,pc+32#64,sp-96#64,sp-720#64,[]⟩,
     event (pc+32#64) (sp-720#64),event (pc+36#64) (sp-720#64),event (pc+40#64) (sp-720#64)]

private theorem reserve_event (s : State) :
    instructionObservation (subImm .sp .sp 624) s = ⟨s.pc,s.pc+4#64,s.sp,s.sp-624#64,[]⟩ := by
  simp [instructionObservation,dataAccesses,subImm,Arm64.execInstWithSvc,Arm64.execAddSubImm,
    Arm64.evalAddSub,State.readReg,State.writeReg,State.writeReg64,State.advancePC]
  exact addWithCarry64_sub s.sp 624#64

private theorem moves_events (s : State) :
    decodedEvents [move .x19 .x2,move .x20 .x0,move .x21 .x1] s =
      [event s.pc s.sp,event (s.pc+4#64) s.sp,event (s.pc+8#64) s.sp] := by
  simp (config := {decide := true}) [event,decodedEvents,instructionObservation,dataAccesses,move,
    Arm64.execInstWithSvc,Arm64.execLogicalShift,Arm64.evalLogical,State.readReg,State.writeReg,
    State.writeReg64,State.advancePC,BitVec.add_assoc]

theorem capture_trace {base : Word} (c : Invocation base) :
    decodedEvents capture c.cpu = captureEvents base c.cpu.sp := by
  have aligned := aligned_sub c.cpu.sp 96#64 (beq_iff_eq.mp c.aligned) (by decide)
  have form : capture = saveCode 96#64 ++ [subImm .sp .sp 624,move .x19 .x2,move .x20 .x0,move .x21 .x1] := rfl
  rw [form,decodedEvents_append,save_code_events _ _ c.aligned aligned (frame_writable c),
    enter_code _ _ c.aligned aligned (frame_writable c)]
  let q := enteredState c.cpu 96#64
  change frameEnterEvents c.cpu.pc c.cpu.sp 96#64 ++
    (instructionObservation (subImm .sp .sp 624) q ::
      decodedEvents [move .x19 .x2,move .x20 .x0,move .x21 .x1] (execute (subImm .sp .sp 624) q)) = _
  have pc : q.pc = base+28#64 := congrArg (·+28#64) c.pc
  have sp : q.sp = c.cpu.sp-96#64 := rfl
  have newSP : (reserveLocals q 624).sp = c.cpu.sp-720#64 := by
    change c.cpu.sp-96#64-624#64 = c.cpu.sp-720#64
    bv_omega
  have newPC : (reserveLocals q 624).pc = base+32#64 := by
    change q.pc+4#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  rw [reserve_event,reserve_locals,moves_events,newPC,newSP,pc,sp,c.pc,captureEvents]
  simp only [BitVec.sub_sub,BitVec.add_assoc]
  rfl

def finishEvents (pc sp link : Word) : List InstructionObservation :=
  event pc sp :: ⟨pc+4#64,pc+8#64,sp,sp+624#64,[]⟩ ::
    frameReturnEvents (pc+8#64) (sp+624#64) 96#64 link

private theorem status_event (s : State) :
    instructionObservation (.moveWide .W64 .MOVZ .x0 0 0) s = event s.pc s.sp := rfl

private theorem release_event (s : State) :
    instructionObservation (addImm .sp .sp 624) s = ⟨s.pc,s.pc+4#64,s.sp,s.sp+624#64,[]⟩ := by
  simp [instructionObservation,dataAccesses,addImm,Arm64.execInstWithSvc,Arm64.execAddSubImm,
    Arm64.evalAddSub,State.readReg,State.writeReg,State.writeReg64,State.advancePC,addWithCarry64_add]

theorem return_trace {base : Word} (c : Invocation base) {s : State} (ready : CanReturn c s) :
    decodedEvents release s = finishEvents (base+964#64) (layout c.cpu).work (c.cpu.readReg64 .lr) := by
  let t := statusSet s
  let r := releaseLocals t 624
  obtain ⟨sp,aligned,readable⟩ := return_access c ready
  have alignedR : r.spAligned = true := aligned
  have readableR (i : Fin 12) : r.mem.canRead (r.sp+BitVec.ofNat 64 (8*i.val)) 8 = true := readable i
  have link : r.mem.read64 (r.sp+8#64) = c.cpu.readReg64 .lr := by
    change s.mem.read64 ((statusSet s).sp+624#64+8#64) = _
    rw [sp]
    trans (frameMem c.cpu 96#64).read64 (c.cpu.sp-96#64+8#64)
    · apply read64_eq_of_cells
      intro i
      apply ready.saved
      change (savedRegion c.cpu).Contains (c.cpu.sp-96#64+8#64+BitVec.ofNat 64 i.val)
      rw [show 8#64 = BitVec.ofNat 64 8 from rfl,BitVec.add_assoc,← BitVec.ofNat_add]
      exact caller_region_contains_offset _ (saved_valid c) _ (by change 8+i.val < 96; have := i.isLt; omega)
    · exact writeWords_word _ _ _ 12 1 (by decide) (by decide)
  have form : decodedEvents release s = instructionObservation (.moveWide .W64 .MOVZ .x0 0 0) s ::
      instructionObservation (addImm .sp .sp 624) t :: decodedEvents (restoreCode 96#64) r := by
    unfold release
    simp only [List.cons_append,decodedEvents]
    change _ :: instructionObservation (addImm .sp .sp 624) t ::
      decodedEvents (restoreCode 96#64) (execute (addImm .sp .sp 624) t) = _
    rw [release_locals]
  have pcT : t.pc = s.pc+4#64 := rfl
  have spT : t.sp = s.sp := rfl
  have pcR : r.pc = t.pc+4#64 := rfl
  have spR : r.sp = t.sp+624#64 := rfl
  rw [form,status_event,release_event,restore_code_events _ _ alignedR readableR,link,pcR,spR,pcT,spT,ready.pc,ready.stack]
  simp only [finishEvents,BitVec.add_assoc]
  rfl

end Crypto.BlsG1AddAffine.ARM64
