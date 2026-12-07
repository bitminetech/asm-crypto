import Proofs.P256PointLoad.ARMPublicInput
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.P256.PointLoad.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append saveCode save_code_events frameEnterEvents
  enter_code enteredState frameMem writeWords_canRead)
open Crypto.Poly1305.ARM64 (callerEnter subImm reserveLocals reserve_locals)

set_option maxRecDepth 17000
set_option maxHeartbeats 700000

private def reserveEvent (pc sp : BitVec 64) : InstructionObservation :=
  ⟨pc, pc + 4#64, sp, sp - 128#64, []⟩

private def setupEvents (pc sp : BitVec 64) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, []⟩, ⟨pc + 4#64, pc + 8#64, sp, sp, []⟩,
   ⟨pc + 8#64, pc + 12#64, sp, sp, []⟩, ⟨pc + 12#64, pc + 16#64, sp, sp, []⟩]

private def tagEvents (pc sp key : BitVec 64) (valid : Bool) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, [⟨false, key, 1⟩]⟩, ⟨pc + 4#64, pc + 8#64, sp, sp, []⟩,
   ⟨pc + 8#64, pc + (if valid then 12#64 else 420#64), sp, sp, []⟩]

private def setupForm : Arm64.Instr → Bool
  | .logicalShift _ _ rd _ _ _ _ | .adr _ rd _ | .moveWide _ _ rd _ _ => decide (rd ≠ .sp)
  | _ => false

open Arm64 in
private theorem setup_step (i : Instr) (s : State) (permitted : setupForm i = true) :
    instructionObservation i s = ⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩ := by
  cases i <;> simp only [setupForm, Bool.false_eq_true, decide_eq_true_eq] at permitted
  all_goals simp [instructionObservation, dataAccesses, execInstWithSvc, execMoveWide,
    State.advancePC, State.writeReg, permitted]
  split <;> simp [State.setPState, permitted]

private def setupSequence (pc sp : BitVec 64) : Nat → List InstructionObservation
  | 0 => []
  | n + 1 => ⟨pc, pc + 4#64, sp, sp, []⟩ :: setupSequence (pc + 4#64) sp n

private theorem setup_sequence (ops : List Arm64.Instr) (s : State) (permitted : ops.all setupForm = true) :
    decodedEvents ops s = setupSequence s.pc s.sp ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih =>
    have good : setupForm op = true ∧ tail.all setupForm = true := by
      simpa only [List.all_cons, Bool.and_eq_true] using permitted
    let next := Arm64.execInstWithSvc Arm64.noSyscalls op s
    have seen := setup_step op s good.1
    have pc : next.pc = s.pc + 4#64 := congrArg InstructionObservation.nextPC seen
    have sp : next.sp = s.sp := congrArg InstructionObservation.nextSP seen
    rw [decodedEvents, seen, ih next good.2, pc, sp]
    rfl

private theorem setup_events (s : State) : decodedEvents setup s = setupEvents s.pc s.sp := by
  rw [setup_sequence setup s (by decide +kernel)]
  simp only [setupSequence, show setup.length = 4 from rfl, setupEvents, BitVec.add_assoc]
  rfl

open Arm64 in
private theorem tag_events (s : State) (access : s.mem.canRead (s.regs.regs 20#5) 1 = true) :
    decodedEvents testTag s = tagEvents s.pc s.sp (s.readReg64 .x20) (s.mem.read8 (s.readReg64 .x20) == 4#8) := by
  simp (config := {decide := true}) [testTag, decodedEvents, tagEvents, instructionObservation, dataAccesses,
    execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    Memory.readSized, MemWidth.bytes, State.readReg, State.writeReg, State.readReg64, State.writeReg64,
    RegFile.read, RegFile.write, Reg.x20, Reg.x9, Reg.xzr, State.advancePC, State.setPC, State.setPState,
    State.readReg32, BitVec.truncate_eq_setWidth, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
    execAddSubImm, evalAddSub, ConditionHolds, access, tagZero, BitVec.add_assoc]
  split <;> simp_all

private theorem entry_observations {base : BitVec 64} (c : Invocation base) :
    decodedEvents tagPrefix c.cpu = frameEnterEvents base c.cpu.sp 96#64 ++
      [reserveEvent (base + 28#64) (c.cpu.sp - 96#64)] ++ setupEvents (base + 32#64) (c.cpu.sp - 224#64) ++
      tagEvents (base + 48#64) (c.cpu.sp - 224#64) (inputAt c.cpu).base (decide (validTag c.cpu)) := by
  let s := c.cpu
  let saved := enteredState s 96#64
  let pref := opened s
  let decision := runDecoded setup pref
  let backing := invocation_tag_memory c
  have enterTrace := save_code_events s 96#64 backing.aligned backing.savesAligned backing.saveWritable
  have entered := enter_code s 96#64 backing.aligned backing.savesAligned backing.saveWritable
  have openedEq : Arm64.execInstWithSvc Arm64.noSyscalls (subImm .sp .sp 128) saved = pref :=
    reserve_locals saved 128
  have reserveObs : instructionObservation (subImm .sp .sp 128) saved = reserveEvent saved.pc saved.sp := by
    unfold instructionObservation
    rw [openedEq]
    rfl
  have grant : decision.mem.canRead (decision.regs.regs 20#5) 1 = true := by
    change decision.mem.canRead (decision.readReg64 .x20) 1 = true
    rw [(setup_effect pref).memory, (setup_effect pref).input]
    exact writeWords_canRead s.mem _ _ _ _ _ backing.tagReadable
  have key : decision.readReg64 .x20 = (inputAt s).base := (setup_effect pref).input.trans rfl
  have byte : decision.mem.read8 (decision.readReg64 .x20) =
      s.mem.read8 (inputAt s).base := by
    rw [(setup_effect pref).memory, key]
    exact tag_preserved s backing
  have preparedPC : pref.pc = base + 32#64 := by
    change s.pc + 28#64 + 4#64 = _
    rw [c.entry, BitVec.add_assoc]
    rfl
  have savedPC : saved.pc = base + 28#64 := by change s.pc + 28#64 = _; rw [c.entry]
  have prefSP : pref.sp = s.sp - 224#64 := by
    change s.sp - 96#64 - 128#64 = _
    rw [BitVec.sub_sub]
    rfl
  have statusPC : decision.pc = base + 48#64 := by rw [(setup_effect pref).pc, preparedPC, BitVec.add_assoc]; rfl
  have statusSP : decision.sp = s.sp - 224#64 := (setup_effect pref).stack.trans prefSP
  have savedSP : saved.sp = s.sp - 96#64 := rfl
  have tag : (s.mem.read8 (inputAt s).base == 4#8) = decide (validTag s) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq, validTag, inputAt]
  have reserveDecoded : decodedEvents [subImm .sp .sp 128] saved = [reserveEvent saved.pc saved.sp] := by
    rw [decodedEvents, reserveObs]
    rfl
  have openedNative : runDecoded enter s = pref :=
    Crypto.Poly1305.ARM64.enter_caller s 128 backing.aligned backing.savesAligned backing.saveWritable
  have enteredTrace : decodedEvents enter s =
      frameEnterEvents base s.sp 96#64 ++ [reserveEvent (base + 28#64) (s.sp - 96#64)] := by
    unfold enter callerEnter
    rw [decodedEvents_append, enterTrace, entered, reserveDecoded, savedPC, savedSP, c.entry]
  unfold tagPrefix
  rw [decodedEvents_append, decodedEvents_append, enteredTrace, openedNative, Crypto.Poly1305.ARM64.run_append,
    openedNative, setup_events, tag_events _ grant, preparedPC, prefSP, statusPC, statusSP, byte, key, tag]

theorem entry_events_public {base : BitVec 64} {a b : Invocation base} (same : SamePublic a b) :
    decodedEvents tagPrefix a.cpu = decodedEvents tagPrefix b.cpu := by
  have tag : decide (validTag a.cpu) = decide (validTag b.cpu) := by
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using same.tag
  rw [entry_observations a, entry_observations b, same.stack, same.inputAddress, tag]

end Crypto.P256.PointLoad.ARM64
