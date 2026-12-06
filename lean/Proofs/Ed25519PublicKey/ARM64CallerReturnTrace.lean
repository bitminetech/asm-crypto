import Proofs.Ed25519PublicKey.ARM64CallerEntryTrace
import Proofs.Ed25519PublicKey.ARM64PointCallerFrame

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (instructionObservation runDecoded sp_immediate_observation_eq)
open Crypto.HMACSHA256.ARM64 (decodedEvents frameReturnEvents restoreCode restore_code_events)
open Crypto.Poly1305.ARM64 (callerLeave releaseLocals release_locals)
open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation)
open Crypto.Reference.SHA512Block (Word)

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
