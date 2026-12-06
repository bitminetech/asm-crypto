import Proofs.BlsG2Double.ARMSerial
import Proofs.BlsG2Double.ARMZeroTrace
import Proofs.BlsG2Double.ARMSelectTrace
import Proofs.BlsG2Double.ARMStageTrace

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

namespace Crypto.BlsG2Double.ARM64

open Crypto.ARM64.Imported
open Crypto.BlsG1Double (stages selectMemory)
open Crypto.BlsG1Double.ARM64 (observation)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay run_append addImm subImm reserve_locals reserveLocals release_locals releaseLocals)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append save_code_events enter_code enteredState
  frameEnterEvents frameReturnEvents restore_code_events restoreCode saveCode writeWords_canRead)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.ChaCha20.ARM64 (execute)

structure SamePublic (s t : Arm64.State) : Prop where
  src : s.readReg64 .x1 = t.readReg64 .x1
  dst : s.readReg64 .x0 = t.readReg64 .x0
  stack : s.sp = t.sp
  link : s.readReg64 .lr = t.readReg64 .lr

theorem SamePublic.layout {s t : Arm64.State} (same : SamePublic s t) : layout s = layout t := by
  simp only [ARM64.layout, same.src, same.dst, same.stack]

theorem observed {image : Arm64.Program} {code : List Arm64.Instr} {s out : Arm64.State}
    {trace : List InstructionObservation} (r : Replay image s code trace out) :
    trace = decodedEvents code s := by
  induction r with
  | nil => rfl
  | step _ _ _ _ ih => rw [decodedEvents, ih]; rfl

private theorem capture_aligned (sp : Word) (align : sp &&& 15#64 = 0#64) :
    (sp-96#64) &&& 15#64 = 0#64 := by
  exact aligned_sub sp 96#64 align (by decide +kernel)

private theorem reserve_event (s : Arm64.State) :
    instructionObservation (subImm .sp .sp 960) s = ⟨s.pc,s.pc+4#64,s.sp,s.sp-960#64,[]⟩ := by
  simp [instructionObservation, dataAccesses, subImm, Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.advancePC]
  exact addWithCarry64_sub s.sp 960#64

def captureEvents (pc sp : Word) : List InstructionObservation :=
  frameEnterEvents pc sp 96#64 ++
  [⟨pc+28#64,pc+32#64,sp-96#64,sp-1056#64,[]⟩,
    observation (pc+32#64) (sp-1056#64) [], observation (pc+36#64) (sp-1056#64) []]

private theorem moves_events (s : Arm64.State) :
    decodedEvents [move .x19 .x0, move .x20 .x1] s =
      [observation s.pc s.sp [], observation (s.pc+4#64) s.sp []] := by
  simp (config := {decide := true}) [observation, decodedEvents, instructionObservation, dataAccesses, move,
    Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, BitVec.add_assoc]

theorem capture_trace {base : Word} (c : Invocation base) : decodedEvents capture c.cpu = captureEvents base c.cpu.sp := by
  have frameAligned := capture_aligned _ (beq_iff_eq.mp c.aligned)
  have codeEq : capture = saveCode 96#64 ++ [subImm .sp .sp 960, move .x19 .x0, move .x20 .x1] := rfl
  rw [codeEq, decodedEvents_append, save_code_events _ _ c.aligned frameAligned (frame_writable c),
    enter_code _ _ c.aligned frameAligned (frame_writable c)]
  let q := enteredState c.cpu 96#64
  change frameEnterEvents c.cpu.pc c.cpu.sp 96#64 ++
    (instructionObservation (subImm .sp .sp 960) q ::
      decodedEvents [move .x19 .x0, move .x20 .x1] (execute (subImm .sp .sp 960) q)) = _
  have pc : q.pc = base+28#64 := congrArg (·+28#64) c.pc
  have sp : q.sp = c.cpu.sp-96#64 := rfl
  have newSP : (reserveLocals q 960).sp = c.cpu.sp-1056#64 := by
    change c.cpu.sp-96#64-960#64 = c.cpu.sp-1056#64
    bv_omega
  have newPC : (reserveLocals q 960).pc = base+32#64 := by
    change q.pc+4#64 = _
    rw [pc, BitVec.add_assoc]; rfl
  rw [reserve_event, reserve_locals, moves_events, newPC, newSP, pc, sp, c.pc, captureEvents]
  simp only [BitVec.sub_sub, BitVec.add_assoc, show 28#64+4#64 = 32#64 by rfl,
    show 32#64+4#64 = 36#64 by rfl, show 96#64+960#64 = 1056#64 by rfl]

private theorem release_event (s : Arm64.State) :
    instructionObservation (addImm .sp .sp 960) s = ⟨s.pc,s.pc+4#64,s.sp,s.sp+960#64,[]⟩ := by
  simp [instructionObservation, dataAccesses, addImm, Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.advancePC, addWithCarry64_add]

def releaseEvents (pc sp link : Word) :=
  ⟨pc,pc+4#64,sp,sp+960#64,[]⟩ :: frameReturnEvents (pc+4#64) (sp+960#64) 96#64 link

private theorem return_trace_from {base : Word} (c : Invocation base) {s stageEnd : Arm64.State}
    (atTail : AtWrapper base c.cpu s 356) (selected : Emission (layout c.cpu) s stageEnd)
    (exit : ReturnFacts c.cpu (runDecoded release stageEnd)) :
    decodedEvents release stageEnd = releaseEvents (base + 484#64) (layout c.cpu).work (c.cpu.readReg64 .lr) := by
  let r := releaseLocals stageEnd 960
  have stack : stageEnd.sp = (layout c.cpu).work := selected.stack.trans atTail.pointers.work
  have frame : r.sp = c.cpu.sp-96#64 := by
    change stageEnd.sp+960#64 = _
    rw [stack,layout]
    bv_omega
  have aligned : r.spAligned = true := by
    change (r.sp &&& 15#64 == 0#64) = true
    rw [frame]
    exact beq_iff_eq.mpr (capture_aligned _ (beq_iff_eq.mp c.aligned))
  have readable (i : Fin 12) : r.mem.canRead (r.sp+BitVec.ofNat 64 (8*i.val)) 8 = true := by
    rw [frame]
    change stageEnd.mem.canRead (c.cpu.sp-96#64+BitVec.ofNat 64 (8*i.val)) 8 = true
    rw [selected.memory, selectMemory]
    apply writeWords_canRead
    apply atTail.context.readable
    exact caller_region_read _ _ (saved_valid c) (fun p h => c.readStack p (saved_inside c p h)) _ _
      (by change _ ≤ 96; have := i.isLt; omega)
  have link : r.mem.read64 (r.sp+8#64) = c.cpu.readReg64 .lr := by
    have restore := Crypto.HMACSHA256.ARM64.return_code r 96#64 aligned readable
    have complete : runDecoded release stageEnd = runDecoded (restoreCode 96#64) r := by
      unfold release
      change runDecoded (restoreCode 96#64) (execute (addImm .sp .sp 960) stageEnd) = _
      rw [release_locals]
    have returned := exit.returns
    rw [complete,restore] at returned
    exact returned
  have atRelease : stageEnd.pc = base+484#64 := by
    rw [selected.pc,atTail.pc,BitVec.add_assoc]; rfl
  change instructionObservation (addImm .sp .sp 960) stageEnd ::
    decodedEvents (restoreCode 96#64) (execute (addImm .sp .sp 960) stageEnd) = _
  rw [release_event,release_locals]
  change _ :: decodedEvents (restoreCode 96#64) r = _
  rw [restore_code_events _ _ aligned readable, link]
  have rPC : r.pc = base+484#64+4#64 := congrArg (·+4#64) atRelease
  have rSP : r.sp = (layout c.cpu).work+960#64 := congrArg (·+960#64) stack
  rw [atRelease,stack,rPC,rSP,releaseEvents]

theorem return_trace {base : Word} (c : Invocation base) {s : Arm64.State}
    (atTail : AtWrapper base c.cpu s 356)
    (arithmetic : PlanExecution (layout c.cpu) stages (captured c.cpu).mem s.mem) :
    decodedEvents release (emitted s) = releaseEvents (base + 484#64) (layout c.cpu).work (c.cpu.readReg64 .lr) :=
  return_trace_from c atTail (emission c atTail) (returned c atTail arithmetic).1

theorem transcript_public {base : Word} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    {s t : Arm64.State} {e f : List InstructionObservation}
    (left : Transcript base a.cpu s e) (right : Transcript base b.cpu t f) : e = f := by
  obtain ⟨leftTail, _, _, _, _, _, _, capL, runL, pL, writesL, testL, argsL, emitL, leaveL, rfl⟩ := left.fragments
  obtain ⟨rightTail, _, _, _, _, _, _, capR, runR, pR, writesR, testR, argsR, emitR, leaveR, rfl⟩ := right.fragments
  have head : _ := (observed capL).trans
    ((capture_trace a).trans ((congrArg (captureEvents base) same.stack).trans ((capture_trace b).symm.trans (observed capR).symm)))
  have work := plan_events same.layout runL runR
  have localSP : leftTail.sp = rightTail.sp :=
    pL.pointers.work.trans ((congrArg Layout.work same.layout).trans pR.pointers.work.symm)
  have input : leftTail.readReg64 .x20 = rightTail.readReg64 .x20 :=
    pL.pointers.src.trans ((congrArg Layout.source same.layout).trans pR.pointers.src.symm)
  have output : leftTail.readReg64 .x19 = rightTail.readReg64 .x19 :=
    pL.pointers.dst.trans ((congrArg Layout.destination same.layout).trans pR.pointers.dst.symm)
  have test : decodedEvents zeroTest leftTail = decodedEvents zeroTest rightTail := by
    rw [zero_trace _ (scan_rights a pL),zero_trace _ (scan_rights b pR),pL.pc,pR.pc,localSP,input]
  have zL : Zeroed leftTail (tested leftTail) := zero_effect leftTail (scan_rights a pL)
  have zR : Zeroed rightTail (tested rightTail) := zero_effect rightTail (scan_rights b pR)
  have scanPC : (tested leftTail).pc = (tested rightTail).pc := by rw [zL.pc,zR.pc,pL.pc,pR.pc]
  have scanSP : (tested leftTail).sp = (tested rightTail).sp := by rw [zL.stack,zR.stack,localSP]
  have args : decodedEvents selectArgs (tested leftTail) = decodedEvents selectArgs (tested rightTail) := by
    rw [select_args_trace,select_args_trace,scanPC,scanSP]
  have rL : PreparedSelection (tested leftTail) (atSelect leftTail) := select_addresses (tested leftTail)
  have rR : PreparedSelection (tested rightTail) (atSelect rightTail) := select_addresses (tested rightTail)
  have copies : _ := selection_public (selection_rights a pL) (selection_rights b pR)
    rL.counter rR.counter
    ⟨by rw [rL.pc, rR.pc, scanPC], by rw [rL.sp, rR.sp, scanSP],
      by rw [rL.original, rR.original, zL.input, zR.input, input],
      by rw [rL.computed, rR.computed, scanSP],
      by rw [rL.target, rR.target, zL.output, zR.output, output]⟩ (by decide) emitL emitR
  have returned : decodedEvents release (emitted leftTail) = decodedEvents release (emitted rightTail) := by
    rw [return_trace a pL writesL,return_trace b pR writesR,same.layout,same.link]
  rw [head,work,observed testL,observed testR,test,observed argsL,observed argsR,args,copies,observed leaveL,observed leaveR,returned]

end Crypto.BlsG2Double.ARM64
