import Proofs.KzgFrFromBytes.ARMDecision
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.Kzg.FrFromBytes.ARM64

open Arm64
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (saveCode decodedEvents decodedEvents_append save_code_events
  enteredState frameEnterEvents enter_code frameMem writeWords_canRead)
open Crypto.Kzg.FrFromDigest.ARM64 (loadAndSwap loadedWords load_digest DigestGrant locals allocate argumentAddress)
open Crypto.Poly1305.ARM64 (run_append)

private def loadEvents (pc stack source : Word) : List InstructionObservation :=
  [⟨pc, pc + 4#64, stack, stack, [⟨false, source, 8⟩, ⟨false, source + 8#64, 8⟩]⟩,
   ⟨pc + 4#64, pc + 8#64, stack, stack, [⟨false, source + 16#64, 8⟩, ⟨false, source + 24#64, 8⟩]⟩,
   ⟨pc + 8#64, pc + 12#64, stack, stack, []⟩,
   ⟨pc + 12#64, pc + 16#64, stack, stack, []⟩,
   ⟨pc + 16#64, pc + 20#64, stack, stack, []⟩,
   ⟨pc + 20#64, pc + 24#64, stack, stack, []⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem load_events (s : State) (grant : DigestGrant s) :
    decodedEvents loadAndSwap s = loadEvents s.pc s.sp (s.readReg64 .x1) := by
  have h0 : s.mem.canRead (s.regs.regs 1#5) 8 = true := grant.first
  have h1 : s.mem.canRead (s.regs.regs 1#5 + 8#64) 8 = true := grant.second
  have h2 : s.mem.canRead (s.regs.regs 1#5 + 16#64) 8 = true := grant.third
  have h3 : s.mem.canRead (s.regs.regs 1#5 + 24#64) 8 = true := grant.fourth
  simp [loadAndSwap, decodedEvents, loadEvents, instructionObservation, dataAccesses,
    Arm64.execInstWithSvc, Arm64.execLdp, Arm64.execDataProc1, Arm64.checkAddrSPAligned,
    Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned, Arm64.evalAddrMode, Arm64.Memory.readSized,
    Arm64.State.writeReg, Arm64.State.readReg, Arm64.State.writeReg64, Arm64.State.readReg64,
    Arm64.State.setPC, Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x1,
    Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, h0, h1, h2, h3, BitVec.add_assoc]

private theorem observed_step (i : Arm64.Instr) (s t : State) (finished : runDecoded [i] s = t) :
    instructionObservation i s = ⟨s.pc, t.pc, s.sp, t.sp, dataAccesses i s⟩ :=
  congrArg (fun u : State => (⟨s.pc, u.pc, s.sp, u.sp, dataAccesses i s⟩ : InstructionObservation)) finished


def inputEvents (pc sp source : Word) : List InstructionObservation :=
  frameEnterEvents pc sp 96#64 ++
    [⟨pc + 28#64, pc + 32#64, sp - 96#64, sp - 128#64, []⟩,
     ⟨pc + 32#64, pc + 36#64, sp - 128#64, sp - 128#64, []⟩] ++
    loadEvents (pc + 36#64) (sp - 128#64) source

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem input_events {base : Word} (c : Invocation base) :
    decodedEvents loadPrefix c.cpu = inputEvents base c.cpu.sp (c.cpu.readReg64 .x1) := by
  let s := c.cpu
  let frame := enteredState s 96#64
  have g := c.entryGrants
  have room : argumentAddress frame = locals s := by
    change s.sp - 96#64 - 32#64 = s.sp - 128#64
    rw [BitVec.sub_sub]; rfl
  have reduced : runDecoded [.addSubImm .W64 .SUB .sp .sp 32 false] frame = allocated s := by
    rw [allocate, room]
    simp only [allocated, show frame.pc = s.pc + 28#64 from rfl, BitVec.add_assoc]
    rfl
  have dst : (allocated s).readReg64 .x0 = s.readReg64 .x0 := by
    simp [allocated, enteredState, State.setPC, State.setMem, State.writeReg64, State.readReg64,
      RegFile.read, RegFile.write, Reg.x0, Reg.x29]
  have copied : runDecoded [.logicalShift .W64 .ORR .x19 .xzr .x0 .LSL 0] (allocated s) = savedDestination s := by
    rw [copied_reg, dst]
    simp only [savedDestination, allocated, State.setPC, BitVec.add_assoc]
    rfl
  have read : DigestGrant (savedDestination s) := by
    rcases g.sourceRead with ⟨a,b,d,e⟩
    constructor <;> rw [saved_source, saved_memory] <;> unfold frameMem <;> apply writeWords_canRead
    · exact a
    · exact b
    · exact d
    · exact e
  have code : loadPrefix = (saveCode 96#64 ++ [.addSubImm .W64 .SUB .sp .sp 32 false]) ++
      [.logicalShift .W64 .ORR .x19 .xzr .x0 .LSL 0] ++ loadAndSwap := rfl
  rw [code, decodedEvents_append, decodedEvents_append, decodedEvents_append, run_append, run_append, run_append,
    enter_code _ _ g.stackAligned g.savedAligned g.saved, reduced, copied,
    save_code_events _ _ g.stackAligned g.savedAligned g.saved, load_events _ read]
  have reserveEvent : instructionObservation (.addSubImm .W64 .SUB .sp .sp 32 false) (enteredState c.cpu 96#64) =
      ⟨s.pc + 28#64, s.pc + 32#64, s.sp - 96#64, locals s, []⟩ := observed_step _ frame _ reduced
  have destinationEvent : instructionObservation (.logicalShift .W64 .ORR .x19 .xzr .x0 .LSL 0) (allocated s) =
      ⟨s.pc + 32#64, s.pc + 36#64, locals s, locals s, []⟩ := observed_step _ _ _ copied
  simp only [decodedEvents, reserveEvent, destinationEvent, List.cons_append,
    List.nil_append, inputEvents, saved_source]
  change frameEnterEvents s.pc s.sp 96#64 ++
    [⟨s.pc + 28#64, s.pc + 32#64, s.sp - 96#64, locals s, []⟩] ++
    [⟨s.pc + 32#64, s.pc + 36#64, locals s, locals s, []⟩] ++ loadEvents (s.pc + 36#64) (locals s) _ = _
  rw [c.pc]
  simp only [List.append_assoc, List.singleton_append, locals]
  rfl


def locateEvents (base sp : Word) : List InstructionObservation :=
  let pool := modulusAt base
  [⟨base + 60#64, base + 64#64, sp, sp, []⟩,
   ⟨base + 64#64, base + 68#64, sp, sp, [⟨false, pool, 8⟩, ⟨false, pool + 8#64, 8⟩]⟩,
   ⟨base + 68#64, base + 72#64, sp, sp, [⟨false, pool + 16#64, 8⟩, ⟨false, pool + 24#64, 8⟩]⟩]

attribute [local irreducible] prefixState

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem locate_events (s : State) (grants : TableGrant s) :
    decodedEvents locate (prefixState s) = locateEvents s.pc (locals s) := by
  have h0 := grants.first
  have h1 := grants.second
  have h2 := grants.third
  have h3 := grants.fourth
  rw [prefix_memory] at h0
  change (frameMem s 96#64).canRead (s.pc + 19496#64) 8 = true at h0
  rw [prefix_memory, modulusAt, BitVec.add_assoc] at h1 h2 h3
  change (frameMem s 96#64).canRead (s.pc + 19504#64) 8 = true at h1
  change (frameMem s 96#64).canRead (s.pc + 19512#64) 8 = true at h2
  change (frameMem s 96#64).canRead (s.pc + 19520#64) 8 = true at h3
  simp [locate, locateEvents, decodedEvents, instructionObservation, dataAccesses, execInstWithSvc, execLdp,
    checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, evalAddrMode, Memory.readSized, State.writeReg,
    State.readReg, State.writeReg64, State.readReg64, State.setPC, State.advancePC, RegFile.write, RegFile.read,
    Reg.x2, Reg.x3, Reg.x4, Reg.x5, Reg.x15, modulusAt, prefix_pc, prefix_memory, prefix_stack, arm64R2Offset,
    BitVec.add_assoc, h0, h1, h2, h3]

def compareEvents (pc sp : Word) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, []⟩, ⟨pc + 4#64, pc + 8#64, sp, sp, []⟩,
   ⟨pc + 8#64, pc + 12#64, sp, sp, []⟩, ⟨pc + 12#64, pc + 16#64, sp, sp, []⟩]

set_option maxRecDepth 10000 in
private theorem compare_events (s : State) :
    decodedEvents compareLimbs s = compareEvents s.pc s.sp := by
  simp (config := {decide := true}) [compareLimbs, compareEvents, decodedEvents, instructionObservation, dataAccesses, execInstWithSvc,
    execAddSubShift, execAddSubCarry, evalAddSub, shiftVal, shift64, State.readReg,
    State.writeReg, State.writeReg64, Reg.xzr, State.setPState,
    State.advancePC, BitVec.add_assoc]

def comparisonEvents (base stack source target : Word) : List InstructionObservation :=
  inputEvents base stack source ++ locateEvents base (stack - 128#64) ++
  compareEvents (base + 72#64) (stack - 128#64) ++
  [⟨base + 88#64, target, stack - 128#64, stack - 128#64, []⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4500000 in
theorem comparison_events {base : Word} (c : Invocation base) :
    decodedEvents (beforeTest ++ [test]) c.cpu =
      comparisonEvents base c.cpu.sp (c.cpu.readReg64 .x1) (decided c.cpu).pc := by
  have grant := table_grants c
  have step : instructionObservation test (compared c.cpu) =
      ⟨base + 88#64, (decided c.cpu).pc, locals c.cpu, locals c.cpu, []⟩ := by
    have observed : instructionObservation test (compared c.cpu) =
        ⟨(compared c.cpu).pc, (decided c.cpu).pc, (compared c.cpu).sp, (decided c.cpu).sp,
          dataAccesses test (compared c.cpu)⟩ := rfl
    rw [observed]
    have stack : (compared c.cpu).sp = locals c.cpu :=
      (comparison_effect (located c.cpu)).stack.trans (prefix_stack c.cpu)
    rw [compare_pc c, stack, decision_stack]
    rfl
  have front : runDecoded (loadPrefix ++ locate) c.cpu = located c.cpu := by
    rw [run_append, prefix_effect c, locate_effect _ grant]
  have place : (located c.cpu).pc = base + 72#64 := by
    change c.cpu.pc + 72#64 = _
    rw [c.pc]
  have stack : (located c.cpu).sp = locals c.cpu := prefix_stack c.cpu
  rw [decodedEvents_append, before_effect c, beforeTest, decodedEvents_append, front, compare_events,
    decodedEvents_append, input_events c, prefix_effect c, locate_events _ grant, place, stack]
  rw [decodedEvents, step, c.pc]
  rfl

end Crypto.Kzg.FrFromBytes.ARM64
