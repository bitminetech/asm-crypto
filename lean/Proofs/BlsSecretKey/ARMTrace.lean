import Proofs.BlsSecretKey.ARMContract
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.BlsSecretKey.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append writeWords)
open Crypto.P256.ModAdd (Word)
open Crypto.P256.ModAdd.ARM64 (WriteBlock writeLimbs wordAt)
open Crypto.Poly1305.ARM64 (Replay run_append)

private def linearEvent (pc sp : Word) (accesses : List DataAccess := []) : InstructionObservation :=
  ⟨pc, pc + 4#64, sp, sp, accesses⟩

private def pairAccess (store : Bool) (p : Word) : List DataAccess :=
  [⟨store, p, 8⟩, ⟨store, p + 8#64, 8⟩]

private def inputEvents (pc sp input : Word) : List InstructionObservation :=
  [linearEvent pc sp (pairAccess false input), linearEvent (pc + 4) sp (pairAccess false (input + 16)),
    linearEvent (pc + 8) sp, linearEvent (pc + 12) sp, linearEvent (pc + 16) sp, linearEvent (pc + 20) sp]

private def tableEvents (pc sp table : Word) : List InstructionObservation :=
  [linearEvent pc sp, linearEvent (pc + 4) sp (pairAccess false table),
    linearEvent (pc + 8) sp (pairAccess false (table + 16))]

private def scalarEvents (pc sp : Word) (count : Nat) : List InstructionObservation :=
  (List.range count).map fun i => linearEvent (pc + BitVec.ofNat 64 (4 * i)) sp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem input_events (s : State) (grant : Reads s.mem (s.readReg64 .x0)) :
    decodedEvents loadKey s = inputEvents s.pc s.sp (s.readReg64 .x0) := by
  have h0 := grant 0
  have h1 := grant 1
  have h2 := grant 2
  have h3 := grant 3
  simp (config := {decide := true}) [State.readReg64, Reg.x0, RegFile.read] at h0 h1 h2 h3
  simp (config := {decide := true}) [loadKey, decodedEvents, inputEvents, linearEvent, pairAccess,
    instructionObservation, dataAccesses, execInstWithSvc, execLdp, execDataProc1, checkAddrSPAligned,
    AddrMode.baseReg, checkRegSPAligned, evalAddrMode, Memory.readSized, State.writeReg, State.readReg,
    State.writeReg64, State.readReg64, State.setPC, State.advancePC, RegFile.read, RegFile.write,
    Reg.x0, Reg.x9, Reg.x10, Reg.x11, Reg.x12, h0, h1, h2, h3, BitVec.add_assoc]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem table_events (s : State) (grant : Reads s.mem (tableFrom s)) :
    decodedEvents loadModulus s = tableEvents s.pc s.sp (tableFrom s) := by
  have h0 := grant 0
  have h1 := grant 1
  have h2 := grant 2
  have h3 := grant 3
  simp (config := {decide := true}) [tableFrom, loadModulus, decodedEvents, tableEvents, linearEvent,
    pairAccess, instructionObservation, dataAccesses, execInstWithSvc, execLdp, checkAddrSPAligned,
    AddrMode.baseReg, checkRegSPAligned, evalAddrMode, Memory.readSized, State.writeReg, State.readReg,
    State.writeReg64, State.readReg64, State.setPC, State.advancePC, RegFile.read, RegFile.write,
    Reg.x13, Reg.x14, Reg.x15, Reg.x16, BitVec.add_assoc] at *
  all_goals simp_all [BitVec.add_assoc]

set_option maxRecDepth 12000 in
private theorem combine_events (s : State) : decodedEvents combine s = scalarEvents s.pc s.sp 3 := by
  simp (config := {decide := true}) [combine, decodedEvents, scalarEvents, linearEvent,
    List.range_succ, instructionObservation, dataAccesses, execInstWithSvc, execLogicalShift, evalLogical,
    shiftVal, shift64, State.readReg, State.writeReg, State.writeReg64, State.setPState,
    State.advancePC, BitVec.add_assoc]

set_option maxRecDepth 12000 in
private theorem compare_events (s : State) :
    decodedEvents (compare ++ select) s = scalarEvents s.pc s.sp 5 := by
  have tail := selected (runDecoded compare s)
  have effect := compared s
  rw [decodedEvents_append]
  change decodedEvents compare s ++
    [instructionObservation (.condSelect .W64 .CSEL .x17 .x17 .xzr .CC) (runDecoded compare s)] = _
  have obs : instructionObservation (.condSelect .W64 .CSEL .x17 .x17 .xzr .CC) (runDecoded compare s) =
      linearEvent (s.pc + 16) s.sp := by
    change (⟨_, (runDecoded select (runDecoded compare s)).pc, _,
      (runDecoded select (runDecoded compare s)).sp, []⟩ : InstructionObservation) = _
    rw [tail]
    simp [linearEvent, State.setPC, State.writeReg64, State.writeReg, effect.pc, effect.stack]
  rw [obs]
  simp (config := {decide := true}) [compare, decodedEvents, scalarEvents, linearEvent, List.range_succ,
    instructionObservation, dataAccesses, execInstWithSvc, execAddSubShift, execAddSubCarry, evalAddSub,
    shiftVal, shift64, State.readReg, State.writeReg, State.writeReg64, Reg.xzr, State.setPState,
    State.advancePC, BitVec.add_assoc]

private def tailEvents (accepted : Bool) (pc sp output link : Word) : List InstructionObservation :=
  if accepted then
    [linearEvent pc sp (pairAccess true output), linearEvent (pc + 4) sp (pairAccess true (output + 16)),
      linearEvent (pc + 8) sp, ⟨pc + 12, link, sp, sp, []⟩]
  else [linearEvent pc sp, ⟨pc + 4, link, sp, sp, []⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4500000 in
private theorem accepted_events (s : State) (writable : WriteBlock s.mem (s.readReg64 .x1)) :
    decodedEvents success s = tailEvents true s.pc s.sp (s.readReg64 .x1) (s.readReg64 .lr) := by
  have h0 : s.mem.canWrite (s.regs.regs 1#5) 8 = true := writable.first
  have h1 : s.mem.canWrite (s.regs.regs 1#5 + 8#64) 8 = true := writable.second
  have h2 : s.mem.canWrite (s.regs.regs 1#5 + 16#64) 8 = true := writable.third
  have h3 : s.mem.canWrite (s.regs.regs 1#5 + 24#64) 8 = true := writable.fourth
  simp (config := {decide := true}) [success, tailEvents, linearEvent, pairAccess, decodedEvents,
    instructionObservation, dataAccesses, execInstWithSvc, execStp, checkAddrSPAligned, AddrMode.baseReg,
    checkRegSPAligned, evalAddrMode, Memory.writeSized, execMoveWide, State.writeReg, State.readReg,
    State.writeReg64, State.readReg64, State.setMem, State.setPC, State.advancePC, RegFile.write, RegFile.read,
    Reg.x1, Reg.lr, h0, h1, h2, h3, BitVec.add_assoc]

private theorem rejected_events (s : State) :
    decodedEvents ARM64.failure s = tailEvents false s.pc s.sp (s.readReg64 .x1) (s.readReg64 .lr) := by
  simp (config := {decide := true}) [ARM64.failure, tailEvents, linearEvent, decodedEvents,
    instructionObservation, dataAccesses, execInstWithSvc, execMoveWide, State.writeReg, State.readReg,
    State.readReg64, State.writeReg64, State.setPC, State.advancePC, RegFile.write, RegFile.read, Reg.lr, Reg.x0]

attribute [local irreducible] ready

private def afterCombine (s : State) : State := runDecoded combine (loaded s)

private theorem after_combine_location (s : State) :
    (afterCombine s).pc = s.pc + 36#64 ∧ (afterCombine s).sp = s.sp ∧ (afterCombine s).mem = s.mem := by
  rw [afterCombine, combined]
  simp [loaded, State.writeReg64, State.writeReg, State.setPC, BitVec.add_assoc]

private theorem constant_readable (s : State) (tables : Reads s.mem (pool s)) :
    Reads (afterCombine s).mem (tableFrom (afterCombine s)) := by
  have location := after_combine_location s
  have constant : tableFrom (afterCombine s) = pool s := by
    rw [tableFrom, location.1, pool, BitVec.add_assoc]
    rfl
  rw [constant, location.2.2]
  exact tables

def observations (accepted : Bool) (pc sp input output link : Word) : List InstructionObservation :=
  let decision := pc + if accepted then 72#64 else 88#64
  inputEvents pc sp input ++ scalarEvents (pc + 24) sp 3 ++
    tableEvents (pc + 36) sp (pc + BitVec.ofInt 64 modulusOffset) ++ scalarEvents (pc + 48) sp 5 ++
    [⟨pc + 68, decision, sp, sp, []⟩] ++ tailEvents accepted decision sp output link

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem trace_observations {base : Word} (s : State) (entry : s.pc = base)
    (reads : Reads s.mem (s.readReg64 .x0)) (tables : Reads s.mem (pool s))
    (modulus : Crypto.P256.ModAdd.ARM64.readLimbs s.mem (pool s) = Crypto.Kzg.FrSub.modulusWords)
    (writable : WriteBlock s.mem (s.readReg64 .x1)) (accepted : Bool)
    (valid : accepted = true ↔ validKey s) :
    decodedEvents (path accepted) s =
      observations accepted base s.sp (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .lr) := by
  let b := afterCombine s
  have read : Reads b.mem (tableFrom b) := constant_readable s tables
  have head := ready_state s reads tables modulus
  have complete := serial s reads tables modulus writable accepted valid
  have dest : (decided s).readReg64 .x1 = s.readReg64 .x1 := by
    rw [decided, branch]
    exact head.destination
  have link : (decided s).readReg64 .lr = s.readReg64 .lr := by
    rw [decided, branch]
    exact head.linkage
  have stack : (decided s).sp = s.sp := by
    rw [decided, branch]
    exact head.stack
  have memory : (decided s).mem = s.mem := by
    rw [decided, branch]
    exact head.memory
  have writes : WriteBlock (decided s).mem ((decided s).readReg64 .x1) := by
    rw [memory, dest]
    exact writable
  have done : decodedEvents (if accepted then success else ARM64.failure) (decided s) =
      tailEvents accepted (decided s).pc (decided s).sp ((decided s).readReg64 .x1) ((decided s).readReg64 .lr) := by
    cases accepted
    · exact rejected_events _
    · exact accepted_events _ writes
  have edge : instructionObservation failIfZero (ready s) =
      ⟨s.pc + 68, (decided s).pc, s.sp, s.sp, []⟩ := by
    change (⟨(ready s).pc, (decided s).pc, (ready s).sp, (decided s).sp, []⟩ : InstructionObservation) = _
    rw [head.pc, head.stack, stack]
    rfl
  have initial : decodedEvents entryPrefix s =
      inputEvents s.pc s.sp (s.readReg64 .x0) ++ scalarEvents (s.pc + 24) s.sp 3 ++
        tableEvents (s.pc + 36) s.sp (pool s) ++ scalarEvents (s.pc + 48) s.sp 5 := by
    have regroup : entryPrefix = loadKey ++ (combine ++ (loadModulus ++ (compare ++ select))) := by
      simp only [entryPrefix, List.append_assoc]
    rw [regroup, decodedEvents_append, load_key _ reads, input_events _ reads,
      decodedEvents_append, combine_events, decodedEvents_append]
    change inputEvents s.pc s.sp (s.readReg64 .x0) ++
      (scalarEvents (loaded s).pc (loaded s).sp 3 ++
        (decodedEvents loadModulus b ++ decodedEvents (compare ++ select) (runDecoded loadModulus b))) = _
    rw [table_events _ read, load_modulus _ read, compare_events]
    have pc : b.pc = s.pc + 36#64 := (after_combine_location s).1
    have sp : b.sp = s.sp := (after_combine_location s).2.1
    simp only [modulusLoaded, loaded, State.writeReg64, State.writeReg, State.setPC, tableFrom, pool,
      pc, sp, BitVec.add_assoc, List.append_assoc]
    rfl
  have joined : path accepted = entryPrefix ++ ([failIfZero] ++ if accepted then success else ARM64.failure) := by
    simp only [path, List.append_assoc]
  rw [joined, decodedEvents_append, initial]
  have readyFold : runDecoded entryPrefix s = ready s := by unfold ready; rfl
  rw [readyFold, decodedEvents_append]
  have branchFold : runDecoded [failIfZero] (ready s) = decided s := by unfold decided; rfl
  rw [branchFold]
  change _ ++ ([instructionObservation failIfZero (ready s)] ++ decodedEvents _ (decided s)) = _
  rw [edge, done, dest, link, stack, complete.branchTarget]
  change _ = observations accepted base s.sp (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .lr)
  simp only [observations, pool, List.append_assoc, show s.pc = base from entry]

theorem public_trace {base : Word} {a b : Invocation base} (same : SamePublic a b)
    (accepted : Bool) (validA : accepted = true ↔ validKey a.cpu) (validB : accepted = true ↔ validKey b.cpu)
    {outA outB : State} {left right : List InstructionObservation}
    (runA : Replay (image base) a.cpu (path accepted) left outA)
    (runB : Replay (image base) b.cpu (path accepted) right outB) : left = right := by
  rw [runA.decoded_events, runB.decoded_events, trace_observations a.cpu a.entry a.reads a.tables a.modulus a.writable accepted validA,
    trace_observations b.cpu b.entry b.reads b.tables b.modulus b.writable accepted validB, same.stack, same.secretKeyAddress, same.scalarAddress, same.returnAddress]

end Crypto.BlsSecretKey.ARM64
