import Proofs.HMACSHA256.ARM64FrameTrace
import Proofs.KzgBatchInverse.ARMStart

namespace Crypto.Kzg.BatchInverse.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)



open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.FrInverse (encodeValue)


open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (run_append addImm subImm reserveLocals reserve_locals)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append enter_code enteredState
  frameEnterEvents saveCode save_code_events)
def setupEvents (sp pc : Address) (n : Nat) : List InstructionObservation :=
  (List.range n).map fun i =>
    ⟨pc + BitVec.ofNat 64 (4 * i),pc + BitVec.ofNat 64 (4 * i+4),sp,sp,[]⟩
open Crypto.X25519.Mul.ARM64 (mov)

def initialEvents (pc sp : Address) : List InstructionObservation :=
  frameEnterEvents pc sp 96#64 ++
    [⟨pc + 28#64, pc + 32#64, sp - 96#64, sp - 160#64, []⟩] ++
    setupEvents (sp - 160#64) (pc + 32#64) 2

private theorem reserve_event (s : State) :
    instructionObservation (subImm .sp .sp 64) s =
      ⟨s.pc, s.pc + 4#64, s.sp, s.sp - 64#64, []⟩ := by
  simp [instructionObservation, dataAccesses, subImm, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.evalAddSub, State.readReg, State.writeReg, State.writeReg64,
    State.advancePC]
  exact addWithCarry64_sub s.sp 64#64

private theorem args_events (s : State) :
    decodedEvents [mov .x19 .x2, mov .x20 .x0] s =
      setupEvents s.sp s.pc 2 := by
  simp (config := {decide := true}) [decodedEvents, setupEvents, show List.range 2 = [0,1] by decide, instructionObservation,
    dataAccesses, mov, addImm, Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical,
    Arm64.execAddSubImm, Arm64.evalAddSub, State.readReg, State.writeReg,
    State.writeReg64, State.advancePC, BitVec.add_assoc]

theorem initial_observations (s : State) (aligned : s.spAligned = true)
    (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (writable : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    decodedEvents initial s = initialEvents s.pc s.sp := by
  have shape : initial = saveCode 96#64 ++
      [subImm .sp .sp 64, mov .x19 .x2, mov .x20 .x0] := by decide +kernel
  rw [shape, decodedEvents_append, save_code_events _ _ aligned frameAligned writable,
    enter_code _ _ aligned frameAligned writable]
  let entered := enteredState s 96#64
  let localState := execute (subImm .sp .sp 64) entered
  change frameEnterEvents s.pc s.sp 96#64 ++
    (instructionObservation (subImm .sp .sp 64) entered ::
      decodedEvents [mov .x19 .x2, mov .x20 .x0] localState) = _
  have pos : entered.pc = s.pc + 28#64 := rfl
  have sp : entered.sp = s.sp - 96#64 := rfl
  have localPos : localState.pc = s.pc + 32#64 := by
    dsimp only [localState]
    rw [reserve_locals]
    change entered.pc + 4#64 = _
    rw [pos, BitVec.add_assoc]
    rfl
  have localSP : localState.sp = s.sp - 160#64 := by
    dsimp only [localState]
    rw [reserve_locals]
    change entered.sp - 64#64 = _
    rw [sp, BitVec.sub_sub]
    rfl
  rw [reserve_event, args_events, localPos, localSP, pos, sp]
  simp only [initialEvents, BitVec.add_assoc, BitVec.sub_sub, List.singleton_append, List.append_assoc]
  rfl

theorem load_events (s : State) (r : s.mem.canRead (s.readReg64 .x1) 8 = true) :
    decodedEvents loadSize s = [⟨s.pc,s.pc+4#64,s.sp,s.sp,[⟨false,s.readReg64 .x1,8⟩]⟩] := by
  rw [setup_bytes.1]
  simp (config := {decide := true}) [State.readReg64,Arm64.RegFile.read] at r
  simp (config := {decide := true}) [decodedEvents,instructionObservation,dataAccesses,
    MemWidth.bytes,execInstWithSvc,execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,State.advancePC,r]

theorem Ready.capture_events {c : Context} (h : Ready c c.entry) :
    decodedEvents capture c.entry = initialEvents c.entry.pc c.entry.sp ++
      [⟨c.entry.pc+40#64,c.entry.pc+44#64,c.entry.sp-160#64,c.entry.sp-160#64,
        [⟨false,c.entry.readReg64 .x1,8⟩]⟩] := by
  have e := initial_effect _ h.stackAligned h.frameAligned h.saveWrite
  rw [capture,decodedEvents_append,initial_observations _ h.stackAligned h.frameAligned h.saveWrite,
    load_events _ (by rw [e.memory,e.countPtr];exact h.countRead),e.pc,e.stack,e.countPtr,BitVec.add_assoc]
  rfl

theorem capture_public {c d : Context} (same : Public c d)
    (h : Ready c c.entry) (g : Ready d d.entry) (ls : Live c.entry) (lt : Live d.entry) :
    decodedEvents capture c.entry = decodedEvents capture d.entry ∧ (decodedEvents capture c.entry).length ≤ 20 := by
  have pc : c.entry.pc = d.entry.pc := same.base
  have sp : c.entry.sp = d.entry.sp := congrArg Stack.top same.stack
  have count : c.entry.readReg64 .x1 = d.entry.readReg64 .x1 := congrArg (fun r : Request => r.args.length) same.req
  rw [h.capture_events,g.capture_events,pc,sp,count]
  exact ⟨rfl,by change 11 ≤ 20;decide⟩

end Crypto.Kzg.BatchInverse.ARM64
