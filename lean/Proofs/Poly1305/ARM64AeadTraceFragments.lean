import Proofs.Poly1305.ARM64AeadCode
import Proofs.Poly1305.ARM64MacTraceFragments

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents frameEnterEvents frameReturnEvents decodedEvents_append save_code_events enteredState)

def traceReads (p : Word) (offsets : List Word) : List DataAccess :=
  offsets.map (fun offset => ⟨false, p + offset, 8⟩)

def traceWrites (p : Word) (offsets : List Word) : List DataAccess :=
  offsets.map (fun offset => ⟨true, p + offset, 8⟩)

def stepEvents (pc sp : Word) : List (List DataAccess) → List InstructionObservation
  | [] => []
  | here :: tail => nextEvent pc sp here :: stepEvents (pc + 4#64) sp tail

macro "trace_aead" : tactic => `(tactic|
  simp (config := {decide := true}) [decodedEvents, stepEvents, nextEvent,
    instructionObservation, dataAccesses, traceReads, traceWrites,
    macMove, macAdd, addImm, readWord, setReg, Arm64.execInstWithSvc,
    Arm64.evalLogical, Arm64.execMoveWide, Arm64.execLdr, Arm64.execStr, Arm64.execLdp, Arm64.execStp,
    Arm64.evalAddSub, Arm64.execAddSubImm, Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg,
    Arm64.checkRegSPAligned, Arm64.Memory.readSized, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.shiftVal, Arm64.shift64, addWithCarry64_add, BitVec.add_assoc, BitVec.reduceAdd])

theorem block_arg_events (s : Arm64.State) (aligned : s.spAligned = true)
    (write : s.mem.canWrite (s.sp + 128#64) 4 = true) :
    decodedEvents aeadBlockArgs s =
      stepEvents s.pc s.sp [[], [⟨true, s.sp + 128#64, 4⟩], [], [], []] := by
  simp only [aeadBlockArgs]
  simp (config := {decide := true}) [decodedEvents, stepEvents, nextEvent, instructionObservation,
    dataAccesses, macMove, addImm, Arm64.execInstWithSvc, Arm64.evalLogical, Arm64.evalAddSub,
    Arm64.execStr, Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg,
    Arm64.checkRegSPAligned, Arm64.MemWidth.bytes, Arm64.Memory.writeSized, Arm64.State.setMem,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.shiftVal, Arm64.shift32, Arm64.shift64,
    aligned, write, addWithCarry64_add, BitVec.add_assoc]

theorem init_arg_events (s : Arm64.State) :
    decodedEvents aeadInitArgs s = stepEvents s.pc s.sp [[], []] := by
  simp only [aeadInitArgs]
  trace_aead

set_option maxRecDepth 8192 in
theorem data_arg_events (s : Arm64.State) (low : s.mem.canWrite s.sp 8 = true)
    (high : s.mem.canWrite (s.sp + 8#64) 8 = true) :
    decodedEvents aeadDataArgs s = stepEvents s.pc s.sp [[], [], [], [], [], traceWrites s.sp [0#64, 8#64], []] := by
  simp only [aeadDataArgs, aeadControlArgs]
  trace_aead
  all_goals simp_all [BitVec.add_assoc]

theorem emit_arg_events (s : Arm64.State) :
    decodedEvents aeadEmitArgs s = stepEvents s.pc s.sp [[], []] := by
  simp only [aeadEmitArgs]
  trace_aead

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7200000 in
theorem open_cipher_arg_events (s : Arm64.State) (aligned : s.spAligned = true)
    (counter : s.mem.canWrite (s.sp + 128#64) 4 = true) (count : s.mem.canWrite (s.sp + 136#64) 8 = true) :
    decodedEvents openCipherArgs s = stepEvents s.pc s.sp
      [[], [], [], [⟨true, s.sp + 128#64, 4⟩], [], [], traceWrites s.sp [136#64], [], []] := by
  simp only [openCipherArgs, aeadXorCounter]
  trace_aead
  all_goals simp_all (config := {decide := true, maxSteps := 250000}) [Arm64.MemWidth.bytes, Arm64.Memory.writeSized,
    Arm64.State.setMem, Arm64.State.advancePC, Arm64.State.setPC, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x21, Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned, Arm64.State.spAligned, BitVec.add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 11000000 in
theorem seal_cipher_arg_events (s : Arm64.State) (aligned : s.spAligned = true)
    (counter : s.mem.canWrite (s.sp + 128#64) 4 = true) (count : s.mem.canWrite (s.sp + 136#64) 8 = true)
    (read : s.mem.canRead (s.readReg64 .x21 + 8#64) 8 = true) :
    decodedEvents sealCipherArgs s = stepEvents s.pc s.sp
      [[], [], [], [], [⟨true, s.sp + 128#64, 4⟩], [], traceReads (s.readReg64 .x21) [8#64],
        [], traceWrites s.sp [136#64], [], []] := by
  have readable := canRead_write32 s.mem (s.sp + 128#64) 1#32 _ _ read
  simp only [sealCipherArgs, aeadXorCounter]
  trace_aead
  all_goals simp_all (config := {decide := true, maxSteps := 250000}) [Arm64.MemWidth.bytes, Arm64.Memory.writeSized,
    Arm64.State.setMem, Arm64.State.advancePC, Arm64.State.setPC, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x21, Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned, Arm64.State.spAligned, BitVec.add_assoc]

theorem open_ciphertext_events (s : Arm64.State) (read : s.mem.canRead (s.readReg64 .x21 + 8#64) 8 = true) :
    decodedEvents openCiphertext s = stepEvents s.pc s.sp [traceReads (s.readReg64 .x21) [8#64], []] := by
  simp only [openCiphertext]
  trace_aead
  all_goals simp_all [BitVec.add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7200000 in
theorem aad_arg_events (s : Arm64.State) (low : s.mem.canRead (s.readReg64 .x22 + 8#64) 8 = true)
    (high : s.mem.canRead (s.readReg64 .x22 + 16#64) 8 = true)
    (ctrlLow : s.mem.canWrite s.sp 8 = true) (ctrlHigh : s.mem.canWrite (s.sp + 8#64) 8 = true) :
    decodedEvents aeadAadArgs s =
      stepEvents s.pc s.sp [[], traceReads (s.readReg64 .x22) [8#64], [], traceReads (s.readReg64 .x22) [16#64], [],
        [], traceWrites s.sp [0#64, 8#64], []] := by
  simp only [aeadAadArgs, aeadControlArgs]
  trace_aead
  all_goals simp_all [BitVec.add_assoc]

def branchEvent (pc sp next : Word) : InstructionObservation := ⟨pc, next, sp, sp, []⟩

private theorem final_condition_events (s : Arm64.State) (ops : List Arm64.Instr)
    (condition : Arm64.CondCode) (offset : Word) (actions : List (List DataAccess)) (size : Word)
    (obs : decodedEvents ops s = stepEvents s.pc s.sp actions)
    (pc : (runDecoded ops s).pc = s.pc + size) (sp : (runDecoded ops s).sp = s.sp) :
    decodedEvents (ops ++ [.bCond condition offset]) s =
      stepEvents s.pc s.sp actions ++
      [branchEvent (s.pc + size) s.sp (runDecoded (ops ++ [.bCond condition offset]) s).pc] := by
  rw [decodedEvents_append, run_append, obs]
  congr 1
  let mid := runDecoded ops s
  have one : (runDecoded [.bCond condition offset] mid).sp = mid.sp := by
    simp only [runDecoded, List.foldl_cons, List.foldl_nil, Arm64.execInstWithSvc]
    split <;> rfl
  change [InstructionObservation.mk mid.pc (runDecoded [.bCond condition offset] mid).pc mid.sp
    (runDecoded [.bCond condition offset] mid).sp []] = _
  rw [one, show mid.pc = s.pc + size from pc, show mid.sp = s.sp from sp]
  rfl

private def subtractFlags (r : Arm64.Reg) (value : BitVec 12) : Arm64.Instr :=
  .addSubImm .W64 .SUBS r r value false

private theorem subtract_trace (s : Arm64.State) (r : Arm64.Reg) (value : BitVec 12) (ordinary : r ≠ .sp) :
    instructionObservation (subtractFlags r value) s = nextEvent s.pc s.sp := by
  cases r with
  | sp => contradiction
  | xzr | gpr =>
    simp [instructionObservation, subtractFlags, nextEvent, dataAccesses, Arm64.execInstWithSvc,
      Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.writeReg, Arm64.State.writeReg64]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
theorem seal_capacity_events (s : Arm64.State)
    (count : s.mem.canRead (s.readReg64 .x21 + 16#64) 8 = true)
    (cap : s.mem.canRead (s.readReg64 .x23) 8 = true) :
    decodedEvents sealCapacity s =
      stepEvents s.pc s.sp [[], traceReads (s.readReg64 .x21) [16#64], traceReads (s.readReg64 .x23) [0#64], []] ++
      [branchEvent (s.pc + 16#64) s.sp (runDecoded sealCapacity s).pc] := by
  have cap' : s.mem.canRead (s.regs.regs 23#5) 8 = true := cap
  have count' : s.mem.canRead (s.regs.regs 21#5 + 16#64) 8 = true := count
  let ops := [setReg .x0 1, readWord .x24 .x21 16, readWord .x9 .x23 0, subtractFlags .x9 40]
  change decodedEvents (ops ++ [.bCond .CC 260#64]) s = _
  apply final_condition_events
  · change decodedEvents ops s = _
    simp only [ops, decodedEvents, subtract_trace _ _ _ (by decide : (.x9 : Arm64.Reg) ≠ .sp)]
    trace_aead
    all_goals simp (config := {decide := true}) [count, count', cap', Arm64.Reg.x23, Arm64.State.setPState, Arm64.State.readReg64,
      Arm64.RegFile.read, Arm64.RegFile.write, Arm64.State.writeReg64, Arm64.State.advancePC, BitVec.add_assoc]
  all_goals
    simp only [ops, subtractFlags, runDecoded, List.foldl_cons, List.foldl_nil]
    trace_aead
    all_goals simp (config := {decide := true}) [count, count', cap', Arm64.Reg.x23, Arm64.State.setPState, Arm64.State.readReg64,
      Arm64.RegFile.read, Arm64.RegFile.write, Arm64.State.writeReg64, Arm64.State.advancePC, BitVec.add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
theorem open_tag_length_events (s : Arm64.State)
    (count : s.mem.canRead (s.readReg64 .x21 + 16#64) 8 = true) :
    decodedEvents openTagLength s =
      stepEvents s.pc s.sp [[], traceReads (s.readReg64 .x21) [16#64], []] ++
      [branchEvent (s.pc + 12#64) s.sp (runDecoded openTagLength s).pc] := by
  let ops := [setReg .x0 6, readWord .x24 .x21 16, subtractFlags .x24 16]
  change decodedEvents (ops ++ [.bCond .CC 292#64]) s = _
  apply final_condition_events
  · change decodedEvents ops s = _
    simp only [ops, decodedEvents, subtract_trace _ _ _ (by decide : (.x24 : Arm64.Reg) ≠ .sp)]
    trace_aead
    all_goals simp [count, Arm64.State.setPState, Arm64.State.writeReg64, Arm64.State.advancePC, BitVec.add_assoc]
  all_goals
    simp only [ops, subtractFlags, runDecoded, List.foldl_cons, List.foldl_nil]
    trace_aead
    all_goals simp [count, Arm64.State.setPState, Arm64.State.writeReg64, Arm64.State.advancePC, BitVec.add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
theorem open_capacity_events (s : Arm64.State)
    (cap : s.mem.canRead (s.readReg64 .x23) 8 = true) :
    decodedEvents openCapacity s =
      stepEvents s.pc s.sp [[], traceReads (s.readReg64 .x23) [0#64], []] ++
      [branchEvent (s.pc + 12#64) s.sp (runDecoded openCapacity s).pc] := by
  let ops := [setReg .x0 1, readWord .x9 .x23 0, subtractFlags .x9 24]
  change decodedEvents (ops ++ [.bCond .CC 276#64]) s = _
  apply final_condition_events
  · change decodedEvents ops s = _
    simp only [ops, decodedEvents, subtract_trace _ _ _ (by decide : (.x9 : Arm64.Reg) ≠ .sp)]
    trace_aead
    all_goals simp [cap, Arm64.State.setPState, Arm64.State.writeReg64, Arm64.State.advancePC, BitVec.add_assoc]
  all_goals
    simp only [ops, subtractFlags, runDecoded, List.foldl_cons, List.foldl_nil]
    trace_aead
    all_goals simp [cap, Arm64.State.setPState, Arm64.State.writeReg64, Arm64.State.advancePC, BitVec.add_assoc]

theorem compare_events (s : Arm64.State) (d : Word) :
    let ops : List Arm64.Instr := [.addSubShift .W64 .SUBS .xzr .x9 .x24 .LSL 0, .bCond .CC d]
    decodedEvents ops s = [nextEvent s.pc s.sp, branchEvent (s.pc + 4#64) s.sp (runDecoded ops s).pc] := by
  dsimp only
  let first : List Arm64.Instr := [.addSubShift .W64 .SUBS .xzr .x9 .x24 .LSL 0]
  change decodedEvents (first ++ [.bCond .CC d]) s =
    stepEvents s.pc s.sp [[]] ++ [branchEvent (s.pc + 4#64) s.sp (runDecoded (first ++ [.bCond .CC d]) s).pc]
  apply final_condition_events
  all_goals simp [first, nextEvent, stepEvents, decodedEvents, runDecoded, instructionObservation, dataAccesses,
    Arm64.execInstWithSvc, Arm64.evalAddSub, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
    Arm64.State.setPState]

def aeadEntryEvents (pc sp : Word) : List InstructionObservation :=
  frameEnterEvents pc sp 96#64 ++ [⟨pc + 28#64, pc + 32#64, sp - 96#64, sp - 256#64, []⟩] ++
    stepEvents (pc + 32#64) (sp - 256#64) [[], [], [], [], []]

theorem aead_frame_events (s : Arm64.State)
    (aligned : s.spAligned = true) (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (writes : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    decodedEvents (callerEnter 160) s =
      frameEnterEvents s.pc s.sp 96#64 ++ [⟨s.pc + 28#64, s.pc + 32#64, s.sp - 96#64, s.sp - 256#64, []⟩] := by
  rw [callerEnter, decodedEvents_append, save_code_events _ _ aligned frameAligned writes,
    Crypto.HMACSHA256.ARM64.enter_code _ _ aligned frameAligned writes]
  simp [decodedEvents, enteredState, instructionObservation, dataAccesses, subImm, Arm64.execInstWithSvc,
    Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.setPC, Arm64.State.advancePC, Arm64.State.setMem, BitVec.add_assoc]
  change (Arm64.AddWithCarry64 (s.sp - 96#64) (~~~160#64) true).1 = _
  rw [addWithCarry64_sub, BitVec.sub_sub]
  rfl

theorem aead_arguments_events (s : Arm64.State) :
    decodedEvents aeadArguments s = stepEvents s.pc s.sp [[], [], [], [], []] := by
  change decodedEvents [macMove .x19 .x0, macMove .x20 .x1, macMove .x21 .x2,
    macMove .x22 .x3, macMove .x23 .x4] s = _
  trace_aead

end Crypto.Poly1305.ARM64
