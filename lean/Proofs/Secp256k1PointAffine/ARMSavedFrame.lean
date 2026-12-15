import Proofs.BlsFp2MulNrStandard.ARMFrame
import Proofs.Secp256k1PointAffine.ARMPrepare
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.Secp256k1.PointAffine.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (writeWords savedRegister decodedEvents decodedEvents_length)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (reserveLocals releaseLocals reserve_locals
  checkStraightLine checkStraightLine_permitted fragment_replay run_append addImm release_locals)
open Crypto.BlsFp2MulNrStandard.ARM64 (reserved savedMemory returned leave_effect)

set_option maxRecDepth 16000
set_option maxHeartbeats 7500000

theorem enter_effect (s : Arm64.State)
    (aligned : s.spAligned = true) (frameAligned : (s.sp - 48#64) &&& 15#64 = 0#64)
    (canWrite : ∀ i : Fin 6, s.mem.canWrite (s.sp - 48#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    runDecoded enter s = reserveLocals (reserved s) 96 := by
  have w0 : s.mem.canWrite (s.sp - 48#64) 8 = true := by simpa using canWrite ⟨0, by decide⟩
  have w1 : s.mem.canWrite (s.sp - 48#64 + 8#64) 8 = true := canWrite ⟨1, by decide⟩
  have w2 : s.mem.canWrite (s.sp - 48#64 + 16#64) 8 = true := canWrite ⟨2, by decide⟩
  have w3 : s.mem.canWrite (s.sp - 48#64 + 24#64) 8 = true := canWrite ⟨3, by decide⟩
  have w4 : s.mem.canWrite (s.sp - 48#64 + 32#64) 8 = true := canWrite ⟨4, by decide⟩
  have w5 : s.mem.canWrite (s.sp - 48#64 + 40#64) 8 = true := canWrite ⟨5, by decide⟩
  have oldAligned : s.sp &&& 15#64 = 0#64 := beq_iff_eq.mp aligned
  have addr (off : Word) : s.sp - 48#64 + off = s.sp + (18446744073709551568#64 + off) := by
    bv_omega
  have base : s.sp - 48#64 = s.sp + 18446744073709551568#64 := by bv_omega
  rw [base] at frameAligned w0
  rw [addr, show 18446744073709551568#64 + 8#64 = 18446744073709551576#64 by decide +kernel] at w1
  rw [addr, show 18446744073709551568#64 + 16#64 = 18446744073709551584#64 by decide +kernel] at w2
  rw [addr, show 18446744073709551568#64 + 24#64 = 18446744073709551592#64 by decide +kernel] at w3
  rw [addr, show 18446744073709551568#64 + 32#64 = 18446744073709551600#64 by decide +kernel] at w4
  rw [addr, show 18446744073709551568#64 + 40#64 = 18446744073709551608#64 by decide +kernel] at w5
  have split : enter = (enter.take 4) ++ enter.drop 4 := rfl
  have reserve : runDecoded (enter.take 4) s = reserved s := by
    simp (config := {decide := true, maxDischargeDepth := 64}) [enter, runDecoded,
      Crypto.Poly1305.ARM64.addImm, Arm64.execInstWithSvc, Arm64.execStp, Arm64.execAddSubImm, Arm64.evalAddSub,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
      Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.MemWidth.bytes, Arm64.Memory.writeSized,
      Arm64.State.spAligned, Arm64.State.setPC, Arm64.State.advancePC,
      Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.State.setMem,
      Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc, BitVec.sub_eq_add_neg,
      addWithCarry64_add, Arm64.Reg.x29, Arm64.Reg.lr, Arm64.Reg.x19, Arm64.Reg.x20,
      Arm64.Reg.x21, Arm64.Reg.x22, reserved, savedMemory, writeWords, savedRegister,
      oldAligned, frameAligned, w0, w1, w2, w3, w4, w5]
  conv_lhs => rw [split, Crypto.Poly1305.ARM64.run_append, reserve]
  exact reserve_locals _ _

def openFrame (s : State) : State := runDecoded (enter ++ savePointers) s

private theorem opening_code : checkStraightLine wrapperImage 0 (enter ++ savePointers) = true := by
  decide +kernel

structure Opened {base : BitVec 64} (s t : State) : Prop where
  pc : t.pc = base + 32#64
  stack : t.sp = s.sp - 144#64
  output : t.readReg64 .x19 = s.readReg64 .x1
  input : t.readReg64 .x20 = s.readReg64 .x0
  modulus : t.readReg64 .x21 = base + 0x5d0#64
  memory : t.mem = savedMemory s
  status : t.status = .Running
  x23 : t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23)
  x24 : t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24)
  x25 : t.readReg64 (.gpr 25) = s.readReg64 (.gpr 25)
  x26 : t.readReg64 (.gpr 26) = s.readReg64 (.gpr 26)
  x27 : t.readReg64 (.gpr 27) = s.readReg64 (.gpr 27)
  x28 : t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28)

theorem open_frame {base : BitVec 64} (s : State) (pc : s.pc = base)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running)
    (aligned : s.spAligned = true) (saveAligned : (s.sp - 48#64) &&& 15#64 = 0#64)
    (writes : ∀ i : Fin 6, s.mem.canWrite (s.sp - 48#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    ∃ events, LinkedExecution (imageAt base) s events (openFrame s) ∧
      Opened (base := base) s (openFrame s) ∧ events.length = 8 ∧
      events = decodedEvents (enter ++ savePointers) s := by
  let saved := reserveLocals (reserved s) 96
  have opening : openFrame s = runDecoded savePointers saved := by
    rw [openFrame, run_append, enter_effect _ aligned saveAligned writes]
  have facts := save_pointers saved
  have savedPc : saved.pc = s.pc + 20#64 := by
    change s.pc + 16#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  have opened : Opened (base := base) s (openFrame s) := by
    rw [opening]
    refine ⟨?_, ?_, facts.output.trans ?_, facts.input.trans ?_, ?_, facts.memory, facts.live.trans live,
      facts.x23, facts.x24, facts.x25, facts.x26, facts.x27, facts.x28⟩
    · rw [facts.pc, savedPc, pc, BitVec.add_assoc]
      rfl
    · rw [facts.stack]
      change s.sp - 48#64 - 96#64 = s.sp - 144#64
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

private theorem closing_code : checkStraightLine wrapperImage 124 leave = true := by
  decide +kernel

def closeFrame (s : State) : State := runDecoded leave s

structure Closed (s t : State) : Prop where
  success : t.readReg64 .x0 = s.readReg64 .x0
  pc : t.pc = s.mem.read64 (s.sp + 104#64)
  stack : t.sp = s.sp + 144#64
  registers : ∀ i : Fin 6, t.readReg64 (savedRegister i.val) =
    s.mem.read64 (s.sp + 96#64 + BitVec.ofNat 64 (8 * i.val))
  memory : t.mem = s.mem
  status : t.status = .Running
  x23 : t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23)
  x24 : t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24)
  x25 : t.readReg64 (.gpr 25) = s.readReg64 (.gpr 25)
  x26 : t.readReg64 (.gpr 26) = s.readReg64 (.gpr 26)
  x27 : t.readReg64 (.gpr 27) = s.readReg64 (.gpr 27)
  x28 : t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28)

theorem close_frame {base : BitVec 64} (s : State) (pc : s.pc = base + 124#64)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running)
    (aligned : ((s.sp + 96#64) &&& 15#64 == 0#64) = true)
    (reads : ∀ i : Fin 6, s.mem.canRead (s.sp + 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    ∃ events, LinkedExecution (imageAt base) s events (closeFrame s) ∧ Closed s (closeFrame s) ∧ events.length = 5 ∧ events = decodedEvents leave s := by
  let released := releaseLocals s 96
  have executes : closeFrame s = returned released := by
    change runDecoded (addImm .sp .sp 96 :: Crypto.BlsFp2MulNrStandard.ARM64.leave) s = _
    rw [runDecoded, show Arm64.execInstWithSvc Arm64.noSyscalls (addImm .sp .sp 96) s = released from
      release_locals s 96]
    exact leave_effect released aligned reads
  have facts : Closed s (closeFrame s) := by
    rw [executes]
    refine ⟨rfl, ?_, ?_, ?_, rfl, live, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · change s.mem.read64 (s.sp + 96#64 + 8#64) = _
      rw [BitVec.add_assoc]
      rfl
    · change s.sp + 96#64 + 48#64 = _
      rw [BitVec.add_assoc]
      rfl
    · intro i
      fin_cases i <;> rfl
  obtain ⟨events, run⟩ := fragment_replay closing_code
    (show s.pc = base + BitVec.ofNat 64 124 from pc) loaded facts.status
  refine ⟨events, replay_linked (imageAt := imageAt base) (routine := Image.wrapper) run
    (checkStraightLine_permitted closing_code), facts, ?_, run.decoded_events⟩
  rw [run.decoded_events, decodedEvents_length]
  rfl

private def pairAccesses (write : Bool) (p : Word) : List DataAccess :=
  [⟨write, p, 8⟩, ⟨write, p + 8#64, 8⟩]

private def stackEvents (pc sp : Word) (write : Bool) (offsets : List Word) : List InstructionObservation :=
  match offsets with
  | [] => []
  | d :: rest => ⟨pc, pc + 4#64, sp, sp, pairAccesses write (sp + d)⟩ ::
      stackEvents (pc + 4#64) sp write rest

def frameReturnEvents (pc sp frame link : Word) : List InstructionObservation :=
  stackEvents pc sp false [32#64, 16#64] ++
    [⟨pc + 8#64, pc + 12#64, sp, sp + frame, pairAccesses false sp⟩,
     ⟨pc + 12#64, link, sp + frame, sp + frame, []⟩]

theorem restore_code_events (s : Arm64.State)
    (aligned : s.spAligned = true)
    (canRead : ∀ i : Fin 6, s.mem.canRead (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    decodedEvents Crypto.BlsFp2MulNrStandard.ARM64.leave s = frameReturnEvents s.pc s.sp 48#64 (s.mem.read64 (s.sp + 8#64)) := by
  have inputAligned : s.sp &&& 15#64 = 0#64 := by simpa [Arm64.State.spAligned] using aligned
  have r0 : s.mem.canRead s.sp 8 = true := by simpa using canRead ⟨0, by decide⟩
  have r1 : s.mem.canRead (s.sp + 8#64) 8 = true := canRead ⟨1, by decide⟩
  have r2 : s.mem.canRead (s.sp + 16#64) 8 = true := canRead ⟨2, by decide⟩
  have r3 : s.mem.canRead (s.sp + 24#64) 8 = true := canRead ⟨3, by decide⟩
  have r4 : s.mem.canRead (s.sp + 32#64) 8 = true := canRead ⟨4, by decide⟩
  have r5 : s.mem.canRead (s.sp + 40#64) 8 = true := canRead ⟨5, by decide⟩
  simp (config := { decide := true, maxDischargeDepth := 64 }) [decodedEvents, Crypto.BlsFp2MulNrStandard.ARM64.leave,
    frameReturnEvents, stackEvents, pairAccesses, instructionObservation, dataAccesses,
    Arm64.execInstWithSvc, Arm64.execLdp, Arm64.State.writeReg,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
    Arm64.MemWidth.bytes, Arm64.Memory.readSized, BitVec.add_assoc, Arm64.State.setPC,
    Arm64.State.advancePC, Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.RegFile.read, Arm64.RegFile.write,
    Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22, Arm64.Reg.x23, Arm64.Reg.x24,
    Arm64.Reg.x25, Arm64.Reg.x26, Arm64.Reg.x27, Arm64.Reg.x28, Arm64.Reg.x29, Arm64.Reg.lr,
    Arm64.State.spAligned, aligned, inputAligned, r0, r1, r2, r3, r4, r5]

def exitEvents (pc stack link : BitVec 64) : List InstructionObservation :=
  ⟨pc, pc + 4#64, stack, stack + 96#64, []⟩ ::
    frameReturnEvents (pc + 4#64) (stack + 96#64) 48#64 link

theorem closing_trace (s : State) (aligned : ((s.sp + 96#64) &&& 15#64 == 0#64) = true)
    (readable : ∀ i : Fin 6, s.mem.canRead (s.sp + 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    decodedEvents leave s = exitEvents s.pc s.sp (s.mem.read64 (s.sp + 96#64 + 8#64)) := by
  have one : Arm64.execInstWithSvc Arm64.noSyscalls (addImm .sp .sp 96) s = releaseLocals s 96 :=
    release_locals s 96
  have observation : instructionObservation (addImm .sp .sp 96) s =
      ⟨s.pc, s.pc + 4#64, s.sp, s.sp + 96#64, []⟩ := by
    unfold instructionObservation
    rw [one]
    rfl
  change decodedEvents (addImm .sp .sp 96 :: Crypto.BlsFp2MulNrStandard.ARM64.leave) s = _
  have frameAligned : (releaseLocals s 96).spAligned = true := aligned
  have frameReadable : ∀ i : Fin 6, (releaseLocals s 96).mem.canRead
      ((releaseLocals s 96).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := readable
  rw [decodedEvents, observation, one, restore_code_events _ frameAligned frameReadable]
  rfl

end Crypto.Secp256k1.PointAffine.ARM64
