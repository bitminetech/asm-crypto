import Proofs.BlsMillerAdd.ARMFrame
import Proofs.BlsG2Double.ARMTranscriptTrace
import Proofs.BlsG1AddAffine.ARMLocalTrace

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2800000
namespace Crypto.BlsMillerAdd.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay addImm subImm run_append)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append save_code_events enter_code enteredState
  frameEnterEvents frameReturnEvents restore_code_events restoreCode saveCode return_code)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.BlsG1Double.ARM64 (observation)
open Crypto.ChaCha20.ARM64 (execute)

open Crypto.BlsG2Add.ARM64 (aligned_sub)
open Crypto.BlsMiller.ARM64 (Trace)
open Crypto.BlsMiller (word_writes)

private def tailCode : List Instr := [subImm .sp .sp 672, move .x20 .x0, move .x21 .x1, move .x22 .x2, move .x19 .x3, addImm .x23 .sp 0]

private theorem tail_trace (s t : State) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents tailCode s = decodedEvents tailCode t := by
  simp (config := {decide := true}) [tailCode,decodedEvents,instructionObservation,dataAccesses,
    subImm,move,addImm,Arm64.execInstWithSvc,Arm64.execAddSubImm,Arm64.evalAddSub,
    Arm64.execLogicalShift,Arm64.evalLogical,State.readReg,State.writeReg,State.writeReg64,
    State.advancePC,pc,sp]

private theorem initial_events {base : Word} {s : State} (c : Entry base s) :
    decodedEvents capture s = frameEnterEvents base s.sp 96#64 ++
      decodedEvents tailCode (enteredState s 96#64) := by
  have e := c.ctx.bounds.space.toExtents
  have valid := (partition s).valid e
  have inside := (partition s).inside e
  rw [saves_exact] at valid inside
  have write := word_writes (n := 12) valid
    (fun p h => c.ctx.memory.writes p (.inr (.inr (inside p h)))) (by change 96 ≤ 96; decide)
  have aligned := aligned_sub _ 96#64 (beq_iff_eq.mp c.aligned) (by decide)
  have code : capture = saveCode 96#64 ++ tailCode := rfl
  rw [code,decodedEvents_append,save_code_events _ _ c.aligned aligned write,
    enter_code _ _ c.aligned aligned write,c.pc]

theorem Start.public {base : Word} {s t : State} {es fs : Trace} (x : Start base s es)
    (y : Start base t fs) (a : Entry base s) (b : Entry base t) (sp : s.sp = t.sp) : es = fs := by
  have pc : (enteredState s 96#64).pc = (enteredState t 96#64).pc :=
    congrArg (· + 28#64) (a.pc.trans b.pc.symm)
  have eq : (enteredState s 96#64).sp = (enteredState t 96#64).sp := congrArg (· - 96#64) sp
  rw [BlsG2Double.ARM64.observed x.record,BlsG2Double.ARM64.observed y.record,
    initial_events a,initial_events b,sp,tail_trace _ _ pc eq]

private def resetStatus : Instr := .moveWide .W64 .MOVZ .x0 0 0

private theorem return_prefix_trace (s : State) :
    decodedEvents [resetStatus,addImm .sp .sp 672] s =
      [observation s.pc s.sp [],⟨s.pc+4#64,s.pc+8#64,s.sp,s.sp+672#64,[]⟩] := by
  simp [decodedEvents,observation,instructionObservation,dataAccesses,resetStatus,addImm,Arm64.execInstWithSvc,
    Arm64.execMoveWide,Arm64.execAddSubImm,Arm64.evalAddSub,State.readReg,State.writeReg,State.writeReg64,
    State.advancePC,BitVec.add_assoc,addWithCarry64_add]

theorem return_events {base : Word} {t s : State} {es : Trace} (c : Entry base t) (h : Epilogue base t s es) :
    decodedEvents release s =
      [observation (base+376#64) (locations t).work [],
        ⟨base+376#64+4#64,base+376#64+8#64,(locations t).work,t.sp-96#64,[]⟩] ++
      frameReturnEvents (base+376#64+8#64) (t.sp-96#64) 96#64 (t.readReg64 .lr) := by
  have ready := h.exit
  let cursor := runDecoded [resetStatus,addImm .sp .sp 672] s
  have stack : s.sp+672#64 = t.sp-96#64 := by rw [ready.stack, locations]; bv_omega
  have sp : cursor.sp = t.sp-96#64 := by
    rw [← stack]
    change (execute (addImm .sp .sp 672) (execute resetStatus s)).sp = _
    simp [execute,addImm,resetStatus,Arm64.execInstWithSvc,Arm64.execAddSubImm,Arm64.execMoveWide,
      Arm64.evalAddSub,State.readReg,State.writeReg,State.advancePC,addWithCarry64_add]
  have loc : cursor.pc = base+376#64+8#64 := by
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
    exact ready.readable i
  have code : release = [resetStatus,addImm .sp .sp 672] ++ restoreCode 96 := rfl
  have full : runDecoded release s = runDecoded (restoreCode 96) cursor := by rw [code,run_append]
  have linked := h.effect.link
  rw [full,return_code _ _ aligned readable] at linked
  change cursor.mem.read64 (cursor.sp+8#64) = t.readReg64 .lr at linked
  rw [code,decodedEvents_append,return_prefix_trace,restore_code_events _ _ aligned readable]
  change _ ++ frameReturnEvents cursor.pc cursor.sp 96#64 (cursor.mem.read64 (cursor.sp+8#64)) = _
  rw [linked,loc,sp,ready.pc,stack,ready.stack]

theorem Epilogue.public {base : Word} {s t u v : State} {es fs : Trace}
    (x : Epilogue base s u es) (y : Epilogue base t v fs) (a : Entry base s) (b : Entry base t)
    (sp : s.sp = t.sp) (link : s.readReg64 .lr = t.readReg64 .lr) : es = fs := by
  have work : (locations s).work = (locations t).work := congrArg (· - 768#64) sp
  rw [BlsG2Double.ARM64.observed x.record,BlsG2Double.ARM64.observed y.record,
    return_events a x,return_events b y,sp,link,work]

#print axioms Start.public
#print axioms return_events
#print axioms Epilogue.public

end Crypto.BlsMillerAdd.ARM64
