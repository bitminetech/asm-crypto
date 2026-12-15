import Proofs.Secp256k1PointMul.ARMReplay
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.Secp256k1.PointMul.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem restoreState restoreRegs savedRegister restored_register decodedEvents decodedEvents_length restoreCode frameReturnEvents restore_code_events)
open Crypto.Poly1305.ARM64 (callerEnter callerLeave reserveLocals releaseLocals enter_caller leave_caller
  checkStraightLine checkStraightLine_permitted fragment_replay run_append addImm release_locals)

set_option maxRecDepth 16000
set_option maxHeartbeats 7500000

private theorem closing_code : checkStraightLine mulImage 332 (callerLeave 288) = true := by
  decide +kernel

def closeFrame (s : State) : State := runDecoded (callerLeave 288) s

structure Closed (s t : State) : Prop where
  pc : t.pc = s.mem.read64 (s.sp + 296#64)
  stack : t.sp = s.sp + 384#64
  registers : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) =
    s.mem.read64 (s.sp + 288#64 + BitVec.ofNat 64 (8 * i.val))
  memory : t.mem = s.mem
  status : t.status = .Running

theorem close_frame {base : BitVec 64} (s : State) (pc : s.pc = base + 332#64)
    (loaded : (imageAt base .main).CodeLoaded s.mem) (live : s.status = .Running)
    (aligned : ((s.sp + 288#64) &&& 15#64 == 0#64) = true)
    (reads : ∀ i : Fin 12, s.mem.canRead (s.sp + 288#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    ∃ events, LinkedExecution (imageAt base) s events (closeFrame s) ∧ Closed s (closeFrame s) ∧ events.length = 8 ∧ events = decodedEvents (callerLeave 288) s := by
  let released := releaseLocals s 288
  have executes : closeFrame s = restoreState released 96#64 := leave_caller _ _ aligned reads
  have facts : Closed s (closeFrame s) := by
    rw [executes]
    refine ⟨?_, ?_, restored_register released 96#64, rfl, live⟩
    · change s.mem.read64 (s.sp + 288#64 + 8#64) = _
      rw [BitVec.add_assoc]
      rfl
    · change s.sp + 288#64 + 96#64 = _
      rw [BitVec.add_assoc]
      rfl
  obtain ⟨events, run⟩ := fragment_replay closing_code
    (show s.pc = base + BitVec.ofNat 64 332 from pc) loaded facts.status
  refine ⟨events, replay_linked (imageAt := imageAt base) (routine := Image.main) run
    (checkStraightLine_permitted closing_code), facts, ?_, run.decoded_events⟩
  rw [run.decoded_events, decodedEvents_length]
  rfl

def exitEvents (pc stack link : BitVec 64) : List InstructionObservation :=
  ⟨pc, pc + 4#64, stack, stack + 288#64, []⟩ ::
    frameReturnEvents (pc + 4#64) (stack + 288#64) 96#64 link

theorem closing_trace (s : State) (aligned : ((s.sp + 288#64) &&& 15#64 == 0#64) = true)
    (readable : ∀ i : Fin 12, s.mem.canRead (s.sp + 288#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    decodedEvents (callerLeave 288) s = exitEvents s.pc s.sp (s.mem.read64 (s.sp + 288#64 + 8#64)) := by
  have one : Arm64.execInstWithSvc Arm64.noSyscalls (addImm .sp .sp 288) s = releaseLocals s 288 :=
    release_locals s 288
  have observation : instructionObservation (addImm .sp .sp 288) s =
      ⟨s.pc, s.pc + 4#64, s.sp, s.sp + 288#64, []⟩ := by
    unfold instructionObservation
    rw [one]
    rfl
  change decodedEvents (addImm .sp .sp 288 :: restoreCode 96#64) s = _
  have frameAligned : (releaseLocals s 288).spAligned = true := aligned
  have frameReadable : ∀ i : Fin 12, (releaseLocals s 288).mem.canRead
      ((releaseLocals s 288).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := readable
  rw [decodedEvents, observation, one, restore_code_events _ _ frameAligned frameReadable]
  rfl

end Crypto.Secp256k1.PointMul.ARM64
