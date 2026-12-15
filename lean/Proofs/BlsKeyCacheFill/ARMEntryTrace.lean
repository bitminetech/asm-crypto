import Proofs.BlsKeyCacheFill.ARMEntryPath
import Proofs.BlsKeyCacheFill.ARMEvents
import Proofs.BlsG1Uncompress.ARMDispatch
import Proofs.HMACSHA256.ARM64FrameTrace

set_option maxRecDepth 14000
set_option maxHeartbeats 3500000

namespace Crypto.BlsKeyCacheFill.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (run_append addImm subImm reserveLocals reserve_locals)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append enter_code enteredState
  frameEnterEvents saveCode save_code_events)
open Crypto.BlsG1Uncompress.ARM64 (setupEvents)
open Crypto.X25519.Mul.ARM64 (mov)

def initialEvents (pc sp : Address) : List InstructionObservation :=
  frameEnterEvents pc sp 96#64 ++
    [⟨pc + 28#64, pc + 32#64, sp - 96#64, sp - 240#64, []⟩] ++
    setupEvents (sp - 240#64) (pc + 32#64) 1

private theorem reserve_event (s : State) :
    instructionObservation (subImm .sp .sp 144) s =
      ⟨s.pc, s.pc + 4#64, s.sp, s.sp - 144#64, []⟩ := by
  simp [instructionObservation, dataAccesses, subImm, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.evalAddSub, State.readReg, State.writeReg, State.writeReg64,
    State.advancePC]
  exact addWithCarry64_sub s.sp 144#64

private theorem args_events (s : State) :
    decodedEvents [mov .x19 .x0] s =
      setupEvents s.sp s.pc 1 := by
  simp (config := {decide := true}) [decodedEvents, setupEvents, instructionObservation,
    dataAccesses, mov, addImm, Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical,
    Arm64.execAddSubImm, Arm64.evalAddSub, State.readReg, State.writeReg,
    State.writeReg64, State.advancePC, BitVec.add_assoc]

theorem initial_observations (s : State) (aligned : s.spAligned = true)
    (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (writable : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    decodedEvents initial s = initialEvents s.pc s.sp := by
  have shape : initial = saveCode 96#64 ++
      [subImm .sp .sp 144, mov .x19 .x0] := by decide +kernel
  rw [shape, decodedEvents_append, save_code_events _ _ aligned frameAligned writable,
    enter_code _ _ aligned frameAligned writable]
  let entered := enteredState s 96#64
  let localState := execute (subImm .sp .sp 144) entered
  change frameEnterEvents s.pc s.sp 96#64 ++
    (instructionObservation (subImm .sp .sp 144) entered ::
      decodedEvents [mov .x19 .x0] localState) = _
  have pos : entered.pc = s.pc + 28#64 := rfl
  have sp : entered.sp = s.sp - 96#64 := rfl
  have localPos : localState.pc = s.pc + 32#64 := by
    dsimp only [localState]
    rw [reserve_locals]
    change entered.pc + 4#64 = _
    rw [pos, BitVec.add_assoc]
    rfl
  have localSP : localState.sp = s.sp - 240#64 := by
    dsimp only [localState]
    rw [reserve_locals]
    change entered.sp - 144#64 = _
    rw [sp, BitVec.sub_sub]
    rfl
  rw [reserve_event, args_events, localPos, localSP, pos, sp]
  simp only [initialEvents, BitVec.add_assoc, BitVec.sub_sub, List.singleton_append, List.append_assoc]
  rfl

theorem load_events (s : State) (r : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (c : s.mem.canRead (s.readReg64 .x2) 8 = true)
    (n : s.mem.canRead (s.readReg64 .x3 + 24#64) 8 = true) :
    decodedEvents loadBounds s = straight s.pc s.sp [[⟨false,s.readReg64 .x1,8⟩],
      [⟨false,s.readReg64 .x2,8⟩],[],[⟨false,s.readReg64 .x3+24#64,8⟩]] := by
  rw [bounds_bytes.1]
  simp (config := {decide := true}) [State.readReg64,Arm64.RegFile.read] at r c n
  simp (config := {decide := true}) [straight,decodedEvents,instructionObservation,dataAccesses,
    Arm64.MemWidth.bytes,Arm64.execInstWithSvc,Arm64.execLogicalShift,Arm64.evalLogical,
    Arm64.shiftVal,Arm64.shift64,mov,Arm64.execLdr,Arm64.evalAddrMode,Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned,Arm64.AddrMode.baseReg,State.readReg,State.writeReg,State.readReg64,
    State.writeReg64,Arm64.RegFile.read,Arm64.RegFile.write,State.advancePC,r,c,n]

theorem sumGate_events (s : State) :
    decodedEvents sumGate s = two s.pc s.sp (runDecoded sumGate s).pc := by
  rw [bounds_bytes.2.1]
  simp (config := {decide := true}) [two,decodedEvents,instructionObservation,runDecoded,dataAccesses,
    Arm64.execInstWithSvc,Arm64.execAddSubShift,Arm64.evalAddSub,State.readReg,State.readReg64,
    State.writeReg,State.writeReg64,State.setPState,Arm64.RegFile.read,Arm64.RegFile.write,State.setPC,State.advancePC]
  split <;> rfl

theorem compareCount_events (s : State) :
    decodedEvents compareCount s = two s.pc s.sp (runDecoded compareCount s).pc := by
  rw [bounds_bytes.2.2.1]
  simp (config := {decide := true}) [two,decodedEvents,instructionObservation,runDecoded,dataAccesses,
    Arm64.execInstWithSvc,Arm64.execAddSubShift,Arm64.evalAddSub,State.readReg,State.readReg64,
    State.writeReg,State.writeReg64,State.setPState,Arm64.RegFile.read,Arm64.RegFile.write,State.setPC,State.advancePC]
  split <;> rfl

theorem clip_events (s : State) : decodedEvents clipEnd s = straight s.pc s.sp [[]] := by
  rw [bounds_bytes.2.2.2.1]
  rfl

structure EntryAccess (s : State) : Prop where
  aligned : s.spAligned = true
  frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64
  writable : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  first : (savedMemory s).canRead (s.readReg64 .x1) 8 = true
  count : (savedMemory s).canRead (s.readReg64 .x2) 8 = true
  capacity : (savedMemory s).canRead (s.readReg64 .x3 + 24#64) 8 = true

variable {s t : State}

theorem EntryAccess.init (a : EntryAccess s) : Initialized s (reserved s) :=
  initial_effect _ a.aligned a.frameAligned a.writable

theorem EntryAccess.loads (a : EntryAccess s) : Loaded (reserved s) (loaded s) :=
  bounds_load _ (by rw [a.init.memory,a.init.firstPtr];exact a.first)
    (by rw [a.init.memory,a.init.countPtr];exact a.count) (by rw [a.init.memory,a.init.dest];exact a.capacity)

theorem EntryAccess.header (a : EntryAccess s)
    (intact : Request.read (savedMemory s) (args s) = request s) :
    (loaded s).readReg64 .x20 = BitVec.ofNat 64 (request s).first ∧
    (loaded s).readReg64 .x2 = BitVec.ofNat 64 (request s).count ∧
    (loaded s).readReg64 .x9 = BitVec.ofNat 64 (request s).capacity := by
  rw [a.loads.first,a.loads.count,a.loads.capacity,a.init.memory,a.init.firstPtr,a.init.countPtr,a.init.dest,←intact]
  simp [Request.read,args,savedMemory]

theorem EntryAccess.capture (a : EntryAccess s) :
    decodedEvents capture s = initialEvents s.pc s.sp ++
      straight (s.pc+36#64) (s.sp-240#64) [[⟨false,(request s).args.firstPtr,8⟩],
        [⟨false,(request s).args.countPtr,8⟩],[],[⟨false,(request s).args.cache+24#64,8⟩]] ++
      two (s.pc+36#64+16#64) (s.sp-240#64) (s.pc + (if carry s then 68#64 else 60#64)) := by
  have cap : captured s = runDecoded sumGate (loaded s) := by
    rw [captured,capture_bytes,run_append,run_append];rfl
  rw [capture_bytes,decodedEvents_append,decodedEvents_append,run_append,
    initial_observations _ a.aligned a.frameAligned a.writable]
  rw [show runDecoded initial s = reserved s from rfl,load_events _
    (by rw [a.init.memory,a.init.firstPtr];exact a.first)
    (by rw [a.init.memory,a.init.countPtr];exact a.count)
    (by rw [a.init.memory,a.init.dest];exact a.capacity),
    show runDecoded loadBounds (reserved s) = loaded s from rfl,sumGate_events,←cap,
    (capture_result s a.init a.loads).1,a.loads.pc,a.loads.stack,a.init.stack,a.init.pc,
    a.init.firstPtr,a.init.countPtr,a.init.dest]
  rfl

theorem EntryAccess.stack (a : EntryAccess s) : (captured s).sp = s.sp - 240#64 ∧
    (counted s).sp = s.sp - 240#64 := by
  have cap : captured s = runDecoded sumGate (loaded s) := by
    rw [captured,capture_bytes,run_append,run_append];rfl
  rw [counted,compare_effect,cap,sum_effect]
  exact ⟨a.loads.stack.trans a.init.stack,a.loads.stack.trans a.init.stack⟩

theorem begin_public (a : EntryAccess s) (b : EntryAccess t)
    (ls : Request.read (savedMemory s) (args s) = request s)
    (lt : Request.read (savedMemory t) (args t) = request t)
    (pc : s.pc = t.pc) (stack : s.sp = t.sp) (eq : request s = request t) :
    beginTrace s = beginTrace t := by
  obtain ⟨x,y,z⟩ := a.header ls
  obtain ⟨u,v,w⟩ := b.header lt
  have ca : carry s ↔ carry t := by unfold carry total;rw [x,y,u,v,eq]
  have wi : within s ↔ within t := by unfold within total;rw [x,y,z,u,v,w,eq]
  rw [beginTrace,beginTrace,a.capture,b.capture]
  by_cases h : carry s
  · simp only [if_pos h,if_pos (ca.mp h),clip_events,(capture_result s a.init a.loads).1,
      (capture_result t b.init b.loads).1,a.stack.1,b.stack.1,eq,pc,stack]
  · have k := mt ca.mpr h
    simp only [if_neg h,if_neg k,compareCount_events,clip_events,
      show runDecoded compareCount (captured s) = counted s from rfl,
      show runDecoded compareCount (captured t) = counted t from rfl,
      (compare_result s a.init a.loads h).1,(compare_result t b.init b.loads k).1,
      (capture_result s a.init a.loads).1,(capture_result t b.init b.loads).1,
      a.stack.1,b.stack.1,a.stack.2,b.stack.2,eq,pc,stack,wi]

end Crypto.BlsKeyCacheFill.ARM64
