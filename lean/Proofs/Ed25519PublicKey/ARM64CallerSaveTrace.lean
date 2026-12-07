import Proofs.HMACSHA256.ARM64FrameTrace
import Proofs.ARM64.ImportedTraceRelation
import Proofs.Poly1305.ARM64CallerFrame

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded sp_immediate_observation_eq)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append enteredState enter_code frameEnterEvents saveCode save_code_events)
open Crypto.Poly1305.ARM64 (callerEnter)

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

end Crypto.Ed25519.PublicKey.ARM64
