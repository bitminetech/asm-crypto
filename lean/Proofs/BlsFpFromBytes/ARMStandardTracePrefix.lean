import Proofs.BlsFpFromBytes.ARMStandardDecision
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.BlsFpFromBytes.StandardARM64

open Arm64
open Crypto.BlsFpFromBytes.Standard
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (saveCode decodedEvents decodedEvents_append save_code_events
  enteredState frameEnterEvents enter_code frameMem writeWords_canRead)
open Crypto.BlsFpCanonical.ARM64 (locals allocate argumentAddress)
open Crypto.BlsFpSub.ARM64 (Reads)
open Crypto.Poly1305.ARM64 (run_append)

private def loadEvents (pc stack source : Word) : List InstructionObservation :=
  [⟨pc, pc + 4#64, stack, stack, [⟨false, source, 8⟩, ⟨false, source + 8#64, 8⟩]⟩,
   ⟨pc + 4#64, pc + 8#64, stack, stack, [⟨false, source + 16#64, 8⟩, ⟨false, source + 24#64, 8⟩]⟩,
   ⟨pc + 8#64, pc + 12#64, stack, stack, [⟨false, source + 32#64, 8⟩, ⟨false, source + 40#64, 8⟩]⟩,
   ⟨pc + 12#64, pc + 16#64, stack, stack, []⟩,
   ⟨pc + 16#64, pc + 20#64, stack, stack, []⟩,
   ⟨pc + 20#64, pc + 24#64, stack, stack, []⟩,
   ⟨pc + 24#64, pc + 28#64, stack, stack, []⟩,
   ⟨pc + 28#64, pc + 32#64, stack, stack, []⟩,
   ⟨pc + 32#64, pc + 36#64, stack, stack, []⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem load_events (s : State) (grant : Reads s.mem (s.readReg64 .x0)) :
    decodedEvents loadAndSwap s = loadEvents s.pc s.sp (s.readReg64 .x0) := by
  have h0 : s.mem.canRead (s.regs.regs 0#5) 8 = true := by simpa using grant 0
  have h1 : s.mem.canRead (s.regs.regs 0#5 + 8#64) 8 = true := grant 1
  have h2 : s.mem.canRead (s.regs.regs 0#5 + 16#64) 8 = true := grant 2
  have h3 : s.mem.canRead (s.regs.regs 0#5 + 24#64) 8 = true := grant 3
  have h4 : s.mem.canRead (s.regs.regs 0#5 + 32#64) 8 = true := grant 4
  have h5 : s.mem.canRead (s.regs.regs 0#5 + 40#64) 8 = true := grant 5
  simp [loadAndSwap, decodedEvents, loadEvents, instructionObservation, dataAccesses,
    Arm64.execInstWithSvc, Arm64.execLdp, Arm64.execDataProc1, Arm64.checkAddrSPAligned,
    Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned, Arm64.evalAddrMode, Arm64.Memory.readSized,
    Arm64.State.writeReg, Arm64.State.readReg, Arm64.State.writeReg64, Arm64.State.readReg64,
    Arm64.State.setPC, Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0,
    Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14, h0, h1, h2, h3, h4, h5, BitVec.add_assoc]

private theorem observed_step (i : Arm64.Instr) (s t : State) (finished : runDecoded [i] s = t) :
    instructionObservation i s = ⟨s.pc, t.pc, s.sp, t.sp, dataAccesses i s⟩ :=
  congrArg (fun u : State => (⟨s.pc, u.pc, s.sp, u.sp, dataAccesses i s⟩ : InstructionObservation)) finished


def inputEvents (pc sp source : Word) : List InstructionObservation :=
  frameEnterEvents pc sp 96#64 ++
    [⟨pc + 28#64, pc + 32#64, sp - 96#64, sp - 144#64, []⟩,
     ⟨pc + 32#64, pc + 36#64, sp - 144#64, sp - 144#64, []⟩] ++
    loadEvents (pc + 36#64) (sp - 144#64) source

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem input_events {base : Word} (c : Invocation base) :
    decodedEvents loadPrefix c.cpu = inputEvents base c.cpu.sp (c.cpu.readReg64 .x0) := by
  let s := c.cpu
  let frame := enteredState s 96#64
  have g := c.entryGrants
  have room : argumentAddress frame = locals s := by
    change s.sp - 96#64 - 48#64 = s.sp - 144#64
    rw [BitVec.sub_sub]; rfl
  have reduced : runDecoded [.addSubImm .W64 .SUB .sp .sp 48 false] frame = allocated s := by
    rw [allocate, room]
    simp only [allocated, show frame.pc = s.pc + 28#64 from rfl, BitVec.add_assoc]
    rfl
  have dst : (allocated s).readReg64 .x1 = s.readReg64 .x1 := by
    simp [allocated, enteredState, State.setPC, State.setMem, State.writeReg64, State.readReg64,
      RegFile.read, RegFile.write, Reg.x1, Reg.x29]
  have copied : runDecoded [.logicalShift .W64 .ORR .x19 .xzr .x1 .LSL 0] (allocated s) = savedDestination s := by
    rw [copied_reg, dst]
    simp only [savedDestination, allocated, State.setPC, BitVec.add_assoc]
    rfl
  have read : Reads (savedDestination s).mem ((savedDestination s).readReg64 .x0) := by
    intro i
    rw [saved_source, saved_memory]
    unfold frameMem
    exact writeWords_canRead _ _ _ _ _ _ (c.reads i)
  have code : loadPrefix = (saveCode 96#64 ++ [.addSubImm .W64 .SUB .sp .sp 48 false]) ++
      [.logicalShift .W64 .ORR .x19 .xzr .x1 .LSL 0] ++ loadAndSwap := by
    simp only [loadPrefix, List.append_assoc, List.singleton_append]
    rfl
  rw [code, decodedEvents_append, decodedEvents_append, decodedEvents_append, run_append, run_append, run_append,
    enter_code _ _ g.stackAligned g.savedAligned g.saved, reduced, copied,
    save_code_events _ _ g.stackAligned g.savedAligned g.saved, load_events _ read]
  have reserveEvent : instructionObservation (.addSubImm .W64 .SUB .sp .sp 48 false) (enteredState c.cpu 96#64) =
      ⟨s.pc + 28#64, s.pc + 32#64, s.sp - 96#64, locals s, []⟩ := observed_step _ frame _ reduced
  have destinationEvent : instructionObservation (.logicalShift .W64 .ORR .x19 .xzr .x1 .LSL 0) (allocated s) =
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
  [⟨base + 72#64, base + 76#64, sp, sp, []⟩,
   ⟨base + 76#64, base + 80#64, sp, sp, [⟨false, pool, 8⟩, ⟨false, pool + 8#64, 8⟩]⟩,
   ⟨base + 80#64, base + 84#64, sp, sp, [⟨false, pool + 16#64, 8⟩, ⟨false, pool + 24#64, 8⟩]⟩,
   ⟨base + 84#64, base + 88#64, sp, sp, [⟨false, pool + 32#64, 8⟩, ⟨false, pool + 40#64, 8⟩]⟩]

attribute [local irreducible] prefixState

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem locate_events_from (s : State) (base : Word) (pc : s.pc = base + 72#64)
    (h0 : s.mem.canRead (base + 216#64) 8 = true)
    (h1 : s.mem.canRead (base + 224#64) 8 = true)
    (h2 : s.mem.canRead (base + 232#64) 8 = true)
    (h3 : s.mem.canRead (base + 240#64) 8 = true)
    (h4 : s.mem.canRead (base + 248#64) 8 = true)
    (h5 : s.mem.canRead (base + 256#64) 8 = true) :
    decodedEvents locate s = locateEvents base s.sp := by
  simp [locate, locateEvents, decodedEvents, instructionObservation, dataAccesses, execInstWithSvc, execLdp,
    checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, evalAddrMode, Memory.readSized, State.writeReg,
    State.readReg, State.writeReg64, State.readReg64, State.setPC, State.advancePC, RegFile.write, RegFile.read,
    Reg.x2, Reg.x3, Reg.x4, Reg.x5, Reg.x6, Reg.x7, Reg.x15, modulusAt, pc, arm64PoolDelta,
    BitVec.add_assoc, h0, h1, h2, h3, h4, h5]

private theorem locate_events (s : State) (grants : TableGrant s) :
    decodedEvents locate (prefixState s) = locateEvents s.pc (locals s) := by
  have h0 := grants.first
  have h1 := grants.second
  have h2 := grants.third
  have h3 := grants.fourth
  have h4 := grants.fifth
  have h5 := grants.sixth
  rw [modulusAt] at h0
  rw [modulusAt, BitVec.add_assoc] at h1 h2 h3 h4 h5
  exact (locate_events_from (prefixState s) s.pc (prefix_pc s) h0 h1 h2 h3 h4 h5).trans
    (congrArg (locateEvents s.pc) (prefix_stack s))

def compareEvents (pc sp : Word) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, []⟩, ⟨pc + 4#64, pc + 8#64, sp, sp, []⟩,
   ⟨pc + 8#64, pc + 12#64, sp, sp, []⟩, ⟨pc + 12#64, pc + 16#64, sp, sp, []⟩,
   ⟨pc + 16#64, pc + 20#64, sp, sp, []⟩, ⟨pc + 20#64, pc + 24#64, sp, sp, []⟩]

set_option maxRecDepth 10000 in
private theorem compare_events (s : State) :
    decodedEvents compareLimbs s = compareEvents s.pc s.sp := by
  simp (config := {decide := true}) [compareLimbs, compareEvents, decodedEvents, instructionObservation, dataAccesses, execInstWithSvc,
    execAddSubShift, execAddSubCarry, evalAddSub, shiftVal, shift64, State.readReg,
    State.writeReg, State.writeReg64, Reg.xzr, State.setPState,
    State.advancePC, BitVec.add_assoc]

def comparisonEvents (base stack source target : Word) : List InstructionObservation :=
  inputEvents base stack source ++ locateEvents base (stack - 144#64) ++
  compareEvents (base + 88#64) (stack - 144#64) ++
  [⟨base + 112#64, target, stack - 144#64, stack - 144#64, []⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4500000 in
theorem comparison_events {base : Word} (c : Invocation base) :
    decodedEvents (beforeTest ++ [test]) c.cpu =
      comparisonEvents base c.cpu.sp (c.cpu.readReg64 .x0) (decided c.cpu).pc := by
  have grant := table_grants c
  have step : instructionObservation test (compared c.cpu) =
      ⟨base + 112#64, (decided c.cpu).pc, locals c.cpu, locals c.cpu, []⟩ := by
    have observed : instructionObservation test (compared c.cpu) =
        ⟨(compared c.cpu).pc, (decided c.cpu).pc, (compared c.cpu).sp, (decided c.cpu).sp,
          dataAccesses test (compared c.cpu)⟩ := rfl
    rw [observed]
    have stack : (compared c.cpu).sp = locals c.cpu :=
      (comparison_effect (located c.cpu)).stack.trans ((located_stack c.cpu).trans (prefix_stack c.cpu))
    rw [compare_pc c, stack, decision_stack]
    rfl
  have front : runDecoded (loadPrefix ++ locate) c.cpu = located c.cpu := by
    rw [run_append, prefix_effect c, locate_effect _ grant]
  have place : (located c.cpu).pc = base + 88#64 := by
    change c.cpu.pc + 88#64 = _
    rw [c.pc]
  have stack : (located c.cpu).sp = locals c.cpu := (located_stack c.cpu).trans (prefix_stack c.cpu)
  rw [decodedEvents_append, before_effect c, beforeTest, decodedEvents_append, front, compare_events,
    decodedEvents_append, input_events c, prefix_effect c, locate_events _ grant, place, stack]
  rw [decodedEvents, step, c.pc]
  rfl

end Crypto.BlsFpFromBytes.StandardARM64
