import Proofs.BlsG2Add.ARMReturn
import Proofs.BlsG2Double.ARMTranscriptTrace
import Proofs.BlsG1AddAffine.ARMLocalTrace

set_option autoImplicit false
set_option maxRecDepth 17000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG2Add.ARM64

open Arm64 (State Instr)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay addImm subImm run_append)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append save_code_events enter_code enteredState
  frameEnterEvents frameReturnEvents restore_code_events restoreCode saveCode return_code)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.BlsG1Double.ARM64 (observation)
open Crypto.ChaCha20.ARM64 (execute)

structure SamePublic (s t : State) : Prop where
  first : s.readReg64 .x0 = t.readReg64 .x0
  second : s.readReg64 .x1 = t.readReg64 .x1
  destination : s.readReg64 .x2 = t.readReg64 .x2
  stack : s.sp = t.sp
  link : s.readReg64 .lr = t.readReg64 .lr

theorem SamePublic.layout {s t : State} (same : SamePublic s t) : layout s = layout t := by
  simp only [ARM64.layout,same.first,same.second,same.destination,same.stack]

private theorem capture_tail_events (s : State) :
    decodedEvents [subImm .sp .sp 1056,move .x19 .x0,move .x20 .x1,move .x21 .x2] s =
      [⟨s.pc,s.pc+4#64,s.sp,s.sp-1056#64,[]⟩,
       observation (s.pc+4#64) (s.sp-1056#64) [], observation (s.pc+8#64) (s.sp-1056#64) [],
       observation (s.pc+12#64) (s.sp-1056#64) []] := by
  simp (config := {decide := true}) [decodedEvents,observation,instructionObservation,dataAccesses,subImm,move,
    Arm64.execInstWithSvc,Arm64.execAddSubImm,Arm64.evalAddSub,Arm64.execLogicalShift,Arm64.evalLogical,
    State.readReg,State.writeReg,State.writeReg64,State.advancePC,BitVec.add_assoc]
  exact addWithCarry64_sub s.sp 1056#64

theorem capture_events {base : Word} (a b : Invocation base) (sharing : SamePublic a.cpu b.cpu)
    {left right : List InstructionObservation}
    (p : Replay (Image.wrapper.program base) a.cpu capture left (captured a.cpu))
    (q : Replay (Image.wrapper.program base) b.cpu capture right (captured b.cpu)) : left = right := by
  have trace (c : Invocation base) :
      decodedEvents capture c.cpu = frameEnterEvents base c.cpu.sp 96#64 ++
        [⟨base+28#64,base+28#64+4#64,c.cpu.sp-96#64,c.cpu.sp-96#64-1056#64,[]⟩,
          observation (base+28#64+4#64) (c.cpu.sp-96#64-1056#64) [],
          observation (base+28#64+8#64) (c.cpu.sp-96#64-1056#64) [],
          observation (base+28#64+12#64) (c.cpu.sp-96#64-1056#64) []] := by
    have aligned := aligned_sub _ _ (beq_iff_eq.mp c.aligned) (by decide : (96#64).toNat % 16 = 0)
    have code : capture = saveCode 96#64 ++ [subImm .sp .sp 1056,move .x19 .x0,move .x20 .x1,move .x21 .x2] := rfl
    rw [code,decodedEvents_append,save_code_events _ _ c.aligned aligned (frame_writable c),
      enter_code _ _ c.aligned aligned (frame_writable c),capture_tail_events]
    change frameEnterEvents c.cpu.pc c.cpu.sp 96#64 ++ _ = _
    have loc : (enteredState c.cpu 96#64).pc = base+28#64 := congrArg (·+28#64) c.pc
    have sp : (enteredState c.cpu 96#64).sp = c.cpu.sp-96#64 := rfl
    rw [loc,sp,c.pc]
  rw [BlsG2Double.ARM64.observed p,BlsG2Double.ARM64.observed q,trace,trace,sharing.stack]

private def resetStatus : Instr := .moveWide .W64 .MOVZ .x0 0 0

private theorem return_prefix_trace (s : State) :
    decodedEvents [resetStatus,addImm .sp .sp 1056] s =
      [observation s.pc s.sp [],⟨s.pc+4#64,s.pc+8#64,s.sp,s.sp+1056#64,[]⟩] := by
  simp [decodedEvents,observation,instructionObservation,dataAccesses,resetStatus,addImm,Arm64.execInstWithSvc,
    Arm64.execMoveWide,Arm64.execAddSubImm,Arm64.evalAddSub,State.readReg,State.writeReg,State.writeReg64,
    State.advancePC,BitVec.add_assoc,addWithCarry64_add]

theorem return_events {base : Word} (c : Invocation base) {s : State} (ready : ReturnReady c s) :
    decodedEvents release s =
      [observation (base+1232#64) (layout c.cpu).work [],
        ⟨base+1232#64+4#64,base+1232#64+8#64,(layout c.cpu).work,c.cpu.sp-96#64,[]⟩] ++
      frameReturnEvents (base+1232#64+8#64) (c.cpu.sp-96#64) 96#64 (c.cpu.readReg64 .lr) := by
  let cursor := runDecoded [resetStatus,addImm .sp .sp 1056] s
  have stack : s.sp+1056#64 = c.cpu.sp-96#64 := by rw [ready.stack,layout]; bv_omega
  have sp : cursor.sp = c.cpu.sp-96#64 := by
    rw [← stack]
    change (execute (addImm .sp .sp 1056) (execute resetStatus s)).sp = _
    simp [execute,addImm,resetStatus,Arm64.execInstWithSvc,Arm64.execAddSubImm,Arm64.execMoveWide,
      Arm64.evalAddSub,State.readReg,State.writeReg,State.advancePC,addWithCarry64_add]
  have loc : cursor.pc = base+1232#64+8#64 := by
    change s.pc+4#64+4#64 = _
    rw [ready.pc,BitVec.add_assoc]
    rfl
  have aligned : cursor.spAligned = true := by
    change ((cursor.sp &&& 15#64) == 0#64) = true
    rw [sp]
    exact beq_iff_eq.mpr (aligned_sub _ _ (beq_iff_eq.mp c.aligned) (by decide))
  have readable (i : Fin 12) : cursor.mem.canRead (cursor.sp+BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    change s.mem.canRead (cursor.sp+BitVec.ofNat 64 (8 * i.val)) 8 = true
    rw [sp]
    apply ready.context.readable
    exact caller_region_read _ _ (saved_valid c) (fun p pIn => c.readStack p (saved_inside c p pIn)) _ _
      (by change _ ≤ 96; have := i.isLt; omega)
  have code : release = [resetStatus,addImm .sp .sp 1056] ++ restoreCode 96 := rfl
  have full : finished s = runDecoded (restoreCode 96) cursor := by rw [finished,code,run_append]
  have linked := (return_facts c ready).1.returns
  rw [full,return_code _ _ aligned readable] at linked
  change cursor.mem.read64 (cursor.sp+8#64) = c.cpu.readReg64 .lr at linked
  rw [code,decodedEvents_append,return_prefix_trace,restore_code_events _ _ aligned readable]
  change _ ++ frameReturnEvents cursor.pc cursor.sp 96#64 (cursor.mem.read64 (cursor.sp+8#64)) = _
  rw [linked,loc,sp,ready.pc,stack,ready.stack]

end Crypto.BlsG2Add.ARM64
