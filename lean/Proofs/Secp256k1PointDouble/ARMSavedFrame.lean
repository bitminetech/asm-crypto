import Proofs.Secp256k1PointDouble.ARMFieldCalls
import Proofs.Secp256k1PointDouble.ARMFrame
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.Secp256k1.PointDouble.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem restoreState restoreRegs savedRegister restored_register decodedEvents decodedEvents_length restoreCode frameReturnEvents restore_code_events)
open Crypto.Poly1305.ARM64 (callerEnter callerLeave reserveLocals releaseLocals enter_caller leave_caller
  checkStraightLine checkStraightLine_permitted fragment_replay run_append addImm release_locals)

set_option maxRecDepth 16000
set_option maxHeartbeats 7500000

def openFrame (s : State) : State := runDecoded (callerEnter 288 ++ setup) s

private theorem opening_code : checkStraightLine codeImage 0 (callerEnter 288 ++ setup) = true := by
  decide +kernel

structure Opened {base : BitVec 64} (s t : State) : Prop where
  pc : t.pc = base + 44#64
  stack : t.sp = s.sp - 384#64
  output : t.readReg64 .x19 = s.readReg64 .x1
  input : t.readReg64 .x0 = s.readReg64 .x0
  modulus : t.readReg64 .x28 = base + 0x820#64
  coefficient : t.readReg64 .x27 = base + 0x930#64
  memory : t.mem = frameMem s 96#64
  status : t.status = .Running

theorem open_frame {base : BitVec 64} (s : State) (pc : s.pc = base)
    (loaded : (imageAt base .parent).CodeLoaded s.mem) (live : s.status = .Running)
    (aligned : s.spAligned = true) (saveAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (writes : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    ∃ events, LinkedExecution (imageAt base) s events (openFrame s) ∧
      Opened (base := base) s (openFrame s) ∧ events.length = 11 ∧
      events = decodedEvents (callerEnter 288 ++ setup) s := by
  let saved := reserveLocals (enteredState s 96#64) 288
  have opening : openFrame s = runDecoded setup saved := by
    rw [openFrame, run_append, enter_caller _ _ aligned saveAligned writes]
  have facts := setup_effect saved
  have savedPc : saved.pc = s.pc + 32#64 := by
    change s.pc + 28#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  have opened : Opened (base := base) s (openFrame s) := by
    rw [opening]
    refine ⟨?_, ?_, facts.resultAddress.trans ?_, facts.inputAddress.trans ?_, ?_, ?_, facts.memory, facts.status.trans live⟩
    · rw [facts.pc, savedPc, pc, BitVec.add_assoc]
      rfl
    · rw [facts.stack]
      change s.sp - 96#64 - 288#64 = s.sp - 384#64
      bv_omega
    · rfl
    · rfl
    · rw [facts.modulusAddress, savedPc, pc, BitVec.add_assoc]
      rfl
    · rw [facts.coefficientAddress, savedPc, pc, BitVec.add_assoc]
      rfl
  obtain ⟨events, run⟩ := fragment_replay opening_code (by simpa using pc) loaded opened.status
  refine ⟨events, replay_linked (imageAt := imageAt base) (routine := Routine.parent) run
    (checkStraightLine_permitted opening_code), opened, ?_, run.decoded_events⟩
  rw [run.decoded_events, decodedEvents_length]
  rfl

private theorem closing_code : checkStraightLine codeImage 548 (callerLeave 288) = true := by
  decide +kernel

def closeFrame (s : State) : State := runDecoded (callerLeave 288) s

structure Closed (s t : State) : Prop where
  pc : t.pc = s.mem.read64 (s.sp + 296#64)
  stack : t.sp = s.sp + 384#64
  registers : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) =
    s.mem.read64 (s.sp + 288#64 + BitVec.ofNat 64 (8 * i.val))
  memory : t.mem = s.mem
  status : t.status = .Running

theorem close_frame {base : BitVec 64} (s : State) (pc : s.pc = base + 548#64)
    (loaded : (imageAt base .parent).CodeLoaded s.mem) (live : s.status = .Running)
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
    (show s.pc = base + BitVec.ofNat 64 548 from pc) loaded facts.status
  refine ⟨events, replay_linked (imageAt := imageAt base) (routine := Routine.parent) run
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

end Crypto.Secp256k1.PointDouble.ARM64
