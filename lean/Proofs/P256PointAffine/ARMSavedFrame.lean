import Proofs.P256PointAffine.ARMPrepare
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.P256.PointAffine.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem restoreState restoreRegs savedRegister restored_register decodedEvents decodedEvents_length restoreCode frameReturnEvents restore_code_events)
open Crypto.Poly1305.ARM64 (callerEnter callerLeave reserveLocals releaseLocals enter_caller leave_caller
  checkStraightLine checkStraightLine_permitted fragment_replay run_append addImm release_locals)

set_option maxRecDepth 16000
set_option maxHeartbeats 7500000

def openFrame (s : State) : State := runDecoded (callerEnter 64 ++ savePointers) s

private theorem opening_code : checkStraightLine wrapperImage 0 (callerEnter 64 ++ savePointers) = true := by
  decide +kernel

structure Opened {base : BitVec 64} (s t : State) : Prop where
  pc : t.pc = base + 44#64
  stack : t.sp = s.sp - 160#64
  output : t.readReg64 .x19 = s.readReg64 .x0
  input : t.readReg64 .x20 = s.readReg64 .x1
  modulus : t.readReg64 .x28 = base + 0x5c8#64
  memory : t.mem = frameMem s 96#64
  status : t.status = .Running

theorem open_frame {base : BitVec 64} (s : State) (pc : s.pc = base)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running)
    (aligned : s.spAligned = true) (saveAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (writes : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    ∃ events, LinkedExecution (imageAt base) s events (openFrame s) ∧
      Opened (base := base) s (openFrame s) ∧ events.length = 11 ∧
      events = decodedEvents (callerEnter 64 ++ savePointers) s := by
  let saved := reserveLocals (enteredState s 96#64) 64
  have opening : openFrame s = runDecoded savePointers saved := by
    rw [openFrame, run_append, enter_caller _ _ aligned saveAligned writes]
  have facts := save_pointers saved
  have savedPc : saved.pc = s.pc + 32#64 := by
    change s.pc + 28#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  have opened : Opened (base := base) s (openFrame s) := by
    rw [opening]
    refine ⟨?_, ?_, facts.output.trans ?_, facts.input.trans ?_, ?_, facts.memory, facts.live.trans live⟩
    · rw [facts.pc, savedPc, pc, BitVec.add_assoc]
      rfl
    · rw [facts.stack]
      change s.sp - 96#64 - 64#64 = s.sp - 160#64
      bv_omega
    · rfl
    · rfl
    · rw [facts.modulus, savedPc, pc, BitVec.add_assoc]
      rfl
  obtain ⟨events, run⟩ := fragment_replay opening_code (by simpa using pc) loaded opened.status
  refine ⟨events, replay_linked (imageAt := imageAt base) (routine := Image.wrapper) run
    (checkStraightLine_permitted opening_code), opened, ?_, run.decoded_events⟩
  rw [run.decoded_events, decodedEvents_length]
  rfl

private theorem closing_code : checkStraightLine wrapperImage 160 (callerLeave 64) = true := by
  decide +kernel

def closeFrame (s : State) : State := runDecoded (callerLeave 64) s

structure Closed (s t : State) : Prop where
  pc : t.pc = s.mem.read64 (s.sp + 72#64)
  stack : t.sp = s.sp + 160#64
  registers : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) =
    s.mem.read64 (s.sp + 64#64 + BitVec.ofNat 64 (8 * i.val))
  memory : t.mem = s.mem
  status : t.status = .Running

theorem close_frame {base : BitVec 64} (s : State) (pc : s.pc = base + 160#64)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running)
    (aligned : ((s.sp + 64#64) &&& 15#64 == 0#64) = true)
    (reads : ∀ i : Fin 12, s.mem.canRead (s.sp + 64#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    ∃ events, LinkedExecution (imageAt base) s events (closeFrame s) ∧ Closed s (closeFrame s) ∧ events.length = 8 ∧ events = decodedEvents (callerLeave 64) s := by
  let released := releaseLocals s 64
  have executes : closeFrame s = restoreState released 96#64 := leave_caller _ _ aligned reads
  have facts : Closed s (closeFrame s) := by
    rw [executes]
    refine ⟨?_, ?_, restored_register released 96#64, rfl, live⟩
    · change s.mem.read64 (s.sp + 64#64 + 8#64) = _
      rw [BitVec.add_assoc]
      rfl
    · change s.sp + 64#64 + 96#64 = _
      rw [BitVec.add_assoc]
      rfl
  obtain ⟨events, run⟩ := fragment_replay closing_code
    (show s.pc = base + BitVec.ofNat 64 160 from pc) loaded facts.status
  refine ⟨events, replay_linked (imageAt := imageAt base) (routine := Image.wrapper) run
    (checkStraightLine_permitted closing_code), facts, ?_, run.decoded_events⟩
  rw [run.decoded_events, decodedEvents_length]
  rfl

def exitEvents (pc stack link : BitVec 64) : List InstructionObservation :=
  ⟨pc, pc + 4#64, stack, stack + 64#64, []⟩ ::
    frameReturnEvents (pc + 4#64) (stack + 64#64) 96#64 link

theorem closing_trace (s : State) (aligned : ((s.sp + 64#64) &&& 15#64 == 0#64) = true)
    (readable : ∀ i : Fin 12, s.mem.canRead (s.sp + 64#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    decodedEvents (callerLeave 64) s = exitEvents s.pc s.sp (s.mem.read64 (s.sp + 64#64 + 8#64)) := by
  have one : Arm64.execInstWithSvc Arm64.noSyscalls (addImm .sp .sp 64) s = releaseLocals s 64 :=
    release_locals s 64
  have observation : instructionObservation (addImm .sp .sp 64) s =
      ⟨s.pc, s.pc + 4#64, s.sp, s.sp + 64#64, []⟩ := by
    unfold instructionObservation
    rw [one]
    rfl
  change decodedEvents (addImm .sp .sp 64 :: restoreCode 96#64) s = _
  have frameAligned : (releaseLocals s 64).spAligned = true := aligned
  have frameReadable : ∀ i : Fin 12, (releaseLocals s 64).mem.canRead
      ((releaseLocals s 64).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := readable
  rw [decodedEvents, observation, one, restore_code_events _ _ frameAligned frameReadable]
  rfl

end Crypto.P256.PointAffine.ARM64
