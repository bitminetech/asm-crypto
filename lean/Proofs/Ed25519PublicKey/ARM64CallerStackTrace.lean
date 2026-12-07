import Proofs.HMACSHA256.ARM64FrameTrace
import Proofs.ARM64.ImportedTraceRelation
import Proofs.Poly1305.ARM64CallerFrame

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (instructionObservation runDecoded sp_immediate_observation_eq)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append enteredState enter_code frameEnterEvents saveCode
  save_code_events frameReturnEvents restoreCode restore_code_events)
open Crypto.Poly1305.ARM64 (callerEnter callerLeave releaseLocals release_locals)

theorem callerEnter_tracePublic (locals : BitVec 12) {s t : Arm64.State}
    (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (alignedS : s.spAligned = true) (alignedT : t.spAligned = true)
    (frameS : (s.sp - 96#64) &&& 15#64 = 0#64) (frameT : (t.sp - 96#64) &&& 15#64 = 0#64)
    (writeS : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (writeT : ∀ i : Fin 12, t.mem.canWrite (t.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    decodedEvents (callerEnter locals) s = decodedEvents (callerEnter locals) t := by
  let left := enteredState s 96#64
  let right := enteredState t 96#64
  have top : left.sp = right.sp := congrArg (· - 96#64) sp
  have site : left.pc = right.pc := congrArg (· + 28#64) pc
  have reserve := sp_immediate_observation_eq .SUB locals false left right site top
  have frame : frameEnterEvents s.pc s.sp 96#64 = frameEnterEvents t.pc t.sp 96#64 := by rw [pc, sp]
  have savedS := save_code_events s _ alignedS frameS writeS
  have savedT := save_code_events t _ alignedT frameT writeT
  have stateS : runDecoded (saveCode 96#64) s = left := enter_code s _ alignedS frameS writeS
  have stateT : runDecoded (saveCode 96#64) t = right := enter_code t _ alignedT frameT writeT
  simp only [callerEnter, decodedEvents_append, savedS, savedT, stateS, stateT, frame, decodedEvents]
  exact congrArg (fun e => frameEnterEvents t.pc t.sp 96#64 ++ [e]) reserve

theorem callerLeave_tracePublic (locals : BitVec 12) {s t : Arm64.State}
    (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (alignedS : ((s.sp + locals.zeroExtend 64) &&& 15#64 == 0#64) = true)
    (alignedT : ((t.sp + locals.zeroExtend 64) &&& 15#64 == 0#64) = true)
    (readS : ∀ i : Fin 12,
      s.mem.canRead (s.sp + locals.zeroExtend 64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (readT : ∀ i : Fin 12,
      t.mem.canRead (t.sp + locals.zeroExtend 64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (returnAddress : s.mem.read64 (s.sp + locals.zeroExtend 64 + 8#64) =
      t.mem.read64 (t.sp + locals.zeroExtend 64 + 8#64)) :
    decodedEvents (callerLeave locals) s = decodedEvents (callerLeave locals) t := by
  let releasedS := releaseLocals s locals
  let releasedT := releaseLocals t locals
  have first := sp_immediate_observation_eq .ADD locals false s t pc sp
  have lastPc : releasedS.pc = releasedT.pc := congrArg (· + 4#64) pc
  have lastSp : releasedS.sp = releasedT.sp := congrArg (· + locals.zeroExtend 64) sp
  have retS : decodedEvents (restoreCode 96#64) releasedS =
      frameReturnEvents releasedS.pc releasedS.sp 96#64 (releasedS.mem.read64 (releasedS.sp + 8#64)) :=
    restore_code_events releasedS 96#64 alignedS readS
  have retT : decodedEvents (restoreCode 96#64) releasedT =
      frameReturnEvents releasedT.pc releasedT.sp 96#64 (releasedT.mem.read64 (releasedT.sp + 8#64)) :=
    restore_code_events releasedT 96#64 alignedT readT
  have eventTails : frameReturnEvents releasedS.pc releasedS.sp 96#64 (releasedS.mem.read64 (releasedS.sp + 8#64)) =
      frameReturnEvents releasedT.pc releasedT.sp 96#64 (releasedT.mem.read64 (releasedT.sp + 8#64)) := by
    have sameLR : releasedS.mem.read64 (releasedS.sp + 8#64) = releasedT.mem.read64 (releasedT.sp + 8#64) :=
      returnAddress
    exact congrArg₂ (fun here top => frameReturnEvents here top 96#64 (releasedS.mem.read64 (releasedS.sp + 8#64)))
      lastPc lastSp |>.trans (congrArg (frameReturnEvents releasedT.pc releasedT.sp 96#64) sameLR)
  have rest : decodedEvents (restoreCode 96#64) releasedS = decodedEvents (restoreCode 96#64) releasedT :=
    retS.trans (eventTails.trans retT.symm)
  change instructionObservation (.addSubImm .W64 .ADD .sp .sp locals false) s ::
      decodedEvents (restoreCode 96#64) (Arm64.execInstWithSvc Arm64.noSyscalls (.addSubImm .W64 .ADD .sp .sp locals false) s) =
    instructionObservation (.addSubImm .W64 .ADD .sp .sp locals false) t ::
      decodedEvents (restoreCode 96#64) (Arm64.execInstWithSvc Arm64.noSyscalls (.addSubImm .W64 .ADD .sp .sp locals false) t)
  rw [show Arm64.execInstWithSvc Arm64.noSyscalls (.addSubImm .W64 .ADD .sp .sp locals false) s = releasedS from release_locals s locals,
    show Arm64.execInstWithSvc Arm64.noSyscalls (.addSubImm .W64 .ADD .sp .sp locals false) t = releasedT from release_locals t locals]
  exact congrArg₂ List.cons first rest

end Crypto.Ed25519.PublicKey.ARM64
