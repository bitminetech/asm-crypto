import Proofs.KzgChallenge.ARMCapacityTrace
import Proofs.KzgChallenge.ARMFragments
import Proofs.HMACSHA256.ARM64FrameTrace
import Proofs.KzgChallenge.ARMCapacity
import Proofs.KzgFrInverse.ARMRestoration

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace Crypto.Kzg.Challenge.ARM64.Qualified

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem enter_code saveCode restoreCode
  restoreState restoreRegs return_code savedRegister read64_eq_of_cells
  writeWords_canRead writeWords_word writeWords_outside)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine_permitted)
open Crypto.Kzg.FrInverse.ARM64 (Restoration restore_effect)

structure RejectionGrants (s : State) : Prop where
  aligned : s.spAligned = true
  frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64
  frameRead : ∀ i : Fin 12, s.mem.canRead (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  frameWrite : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  readCapacity : s.mem.canRead (s.readReg64 .x2) 8 = true
  capacityOutsideFrame : ∀ i : Fin 8,
    96 ≤ (s.readReg64 .x2 + BitVec.ofNat 64 i.val - (s.sp - 96#64)).toNat

def rejectOps : List Arm64.Instr :=
  Segment.enter.ops ++ Segment.capacity.ops ++ Segment.reject.ops

private theorem short_state (s : State) :
    runDecoded [setShort] s = (s.writeReg64 .x0 1#64).advancePC := rfl

theorem restore_status (s : State) :
    (restoreState s 96#64).readReg64 .x0 = s.readReg64 .x0 := by
  simp (config := {decide := true}) [restoreState, restoreRegs, Arm64.Reg.x0, Arm64.Reg.x19,
    Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22, Arm64.Reg.x23, Arm64.Reg.x24, Arm64.Reg.x25,
    Arm64.Reg.x26, Arm64.Reg.x27, Arm64.Reg.x28, Arm64.Reg.x29, Arm64.Reg.lr]

open Crypto.HMACSHA256.ARM64 (decodedEvents frameEnterEvents frameReturnEvents save_code_events restore_code_events)

def shortTrace (base sp capacity link : BitVec 64) : List InstructionObservation :=
  let top := sp - 96#64
  let pc := base + 28#64
  frameEnterEvents base sp 96#64 ++
    [⟨pc, pc + 4#64, top, top, [⟨false, capacity, 8⟩]⟩,
     ⟨pc + 4#64, pc + 8#64, top, top, []⟩,
     ⟨pc + 8#64, pc + 12#64, top, top, []⟩,
     ⟨pc + 12#64, pc + 16#64, top, top, []⟩,
     ⟨pc + 16#64, base + 200#64, top, top, []⟩] ++
    (⟨base + 200#64, base + 204#64, top, top, []⟩ ::
      frameReturnEvents (base + 204#64) top 96#64 link)

private theorem replay_output {program : Arm64.Program} {s out ops obs}
    (path : Replay program s ops obs out) : runDecoded ops s = out := by
  induction path with
  | nil => rfl
  | step _ _ _ _ ih => exact ih

theorem rejection_replay (profile : Profile) (base : BitVec 64) (s : State)
    (grants : RejectionGrants s) (pc : s.pc = base) (live : s.status = .Running)
    (loaded : (program profile.delivery base).CodeLoaded s.mem)
    (short : (s.mem.read64 (s.readReg64 .x2)).toNat < 131240) :
    ∃ events out, Replay (program profile.delivery base) s rejectOps events out ∧
      events = shortTrace base s.sp (s.readReg64 .x2) (s.readReg64 .lr) ∧
      events.length = 20 ∧ out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧
      out.status = .Running ∧ out.readReg64 .x0 = 1#64 ∧
      (∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)) ∧
      (∀ p, 96 ≤ (p - (s.sp - 96#64)).toNat → out.mem.cells p = s.mem.cells p) := by
  let entered := enteredState s 96#64
  have start : runDecoded Segment.enter.ops s = entered :=
    enter_code s _ grants.aligned grants.frameAligned grants.frameWrite
  have startLive : (runDecoded Segment.enter.ops s).status = .Running := by
    rw [start]
    exact live
  obtain ⟨initial, beginRun, initialSize⟩ :=
    delivery_replay profile base .enter s (by simpa [Segment.offset] using pc) loaded startLive
  rw [start] at beginRun
  have codeAfterEnter := beginRun.keeps_code (by decide +kernel) loaded
  have capacityPointer : entered.readReg64 .x2 = s.readReg64 .x2 := rfl
  have entryMem : entered.mem = frameMem s 96#64 := rfl
  have entryStack : entered.sp = s.sp - 96#64 := rfl
  have capacity : entered.mem.read64 (entered.readReg64 .x2) = s.mem.read64 (s.readReg64 .x2) := by
    rw [entryMem, capacityPointer]
    exact read64_eq_of_cells _ fun i => writeWords_outside _ _ _ _ _ (grants.capacityOutsideFrame i)
  have canRead : entered.mem.canRead (entered.readReg64 .x2) 8 = true := by
    rw [entryMem, capacityPointer]
    exact writeWords_canRead _ _ _ _ _ _ grants.readCapacity
  have entryPC : entered.pc = base + 28#64 := congrArg (· + 28#64) pc
  obtain ⟨middle, checked, guardRun, middleSize, checkPC, checkMem, checkStack, checkLive⟩ :=
    replay_capacity profile base entered entryPC codeAfterEnter live canRead
  have shortPC : checked.pc = base + 200#64 := by rw [checkPC, capacity, if_pos short]
  have codeAfterGuard := guardRun.keeps_code (by decide +kernel) codeAfterEnter
  let failure := runDecoded [setShort] checked
  have failureSP : failure.sp = s.sp - 96#64 := checkStack.trans entryStack
  have failureMem : failure.mem = frameMem s 96#64 := checkMem.trans entryMem
  have failureLive : failure.status = .Running := checkLive
  have ready : Restoration s failure := by
    refine ⟨failureSP, ?_, ?_, ?_⟩
    · rw [Arm64.State.spAligned, failureSP, grants.frameAligned]
      rfl
    · intro i
      rw [failureSP, failureMem]
      exact writeWords_canRead _ _ _ _ _ _ (grants.frameRead i)
    · intro i
      rw [failureMem, failureSP]
      exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  obtain ⟨returned, stack, mem, status, saved⟩ := restore_effect ready
  let out := runDecoded (restoreCode 96#64) failure
  have finish : runDecoded Segment.reject.ops checked = out := rfl
  have done : (runDecoded Segment.reject.ops checked).status = .Running := by
    rw [finish]
    exact status.trans failureLive
  obtain ⟨final, endRun, finalSize⟩ :=
    delivery_replay profile base .reject checked shortPC codeAfterGuard done
  rw [finish] at endRun
  have code : Replay (program profile.delivery base) s rejectOps (initial ++ middle ++ final) out :=
    (beginRun.append guardRun).append endRun
  have retStatus : out.readReg64 .x0 = 1#64 := by
    change (runDecoded (restoreCode 96#64) failure).readReg64 .x0 = _
    rw [return_code failure _ ready.aligned ready.readable, restore_status]
    rfl
  have initialTrace : initial = frameEnterEvents base s.sp 96#64 := by
    rw [replay_observes beginRun]
    exact (save_code_events s _ grants.aligned grants.frameAligned grants.frameWrite).trans (by rw [pc])
  have checkedRun : runDecoded checkOps entered = checked := replay_output guardRun
  have middleTrace := (replay_observes guardRun).trans (capacity_events entered canRead)
  rw [checkedRun, shortPC, entryPC, entryStack, capacityPointer] at middleTrace
  have failurePC : failure.pc = base + 204#64 := by
    change checked.pc + 4#64 = _
    rw [shortPC, BitVec.add_assoc]
    rfl
  have link := ready.preserved ⟨1, by decide⟩
  change failure.mem.read64 (failure.sp + 8#64) = s.readReg64 .lr at link
  have finalTrace : final =
      ⟨base + 200#64, base + 204#64, s.sp - 96#64, s.sp - 96#64, []⟩ ::
      frameReturnEvents (base + 204#64) (s.sp - 96#64) 96#64 (s.readReg64 .lr) := by
    rw [replay_observes endRun]
    change (⟨checked.pc, failure.pc, checked.sp, failure.sp, []⟩ : InstructionObservation) ::
      decodedEvents (restoreCode 96#64) failure = _
    rw [restore_code_events failure _ ready.aligned ready.readable, link, failurePC, failureSP,
      shortPC, checkStack, entryStack]
  refine ⟨_, out, code, ?_, ?_, returned, stack, done, retStatus, saved, ?_⟩
  · rw [initialTrace, middleTrace, finalTrace]; rfl
  · simp only [List.length_append, initialSize, middleSize, finalSize]
    decide +kernel
  · intro p outside
    rw [mem, failureMem]
    exact writeWords_outside _ _ _ _ _ outside

#print axioms rejection_replay

end Crypto.Kzg.Challenge.ARM64.Qualified
