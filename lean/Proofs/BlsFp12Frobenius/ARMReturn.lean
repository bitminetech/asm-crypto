import Proofs.BlsFp12Frobenius.ARMLoop
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.BlsFp12Frobenius.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (releaseLocals release_locals addImm callerLeave leave_caller)
open Crypto.HMACSHA256.ARM64 (frameMem read64_eq_of_cells writeWords_word restoreState restored_register savedRegister
  decodedEvents restoreCode restore_code_events frameReturnEvents)
open Crypto.BlsFp12Mul (values element whole)

structure Return (initial out : Arm64.State) : Prop where
  value : values out.mem (output initial) = reference (element initial.mem (input initial))
  pc : out.pc = initial.readReg64 .lr
  stack : out.sp = initial.sp
  live : out.status = .Running
  zero : out.readReg64 .x0 = 0#64
  restored : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = initial.readReg64 (savedRegister i.val)
  frame : ∀ p, ¬(ARM64.stack initial).Contains p → ¬(whole (output initial)).Contains p →
    out.mem.cells p = initial.mem.cells p

private theorem release_sp {base : Word} (c : Invocation base) {s : Arm64.State}
    (h : s.sp = scratch c.cpu) : s.sp + 96#64 = c.cpu.sp - 96#64 := by
  rw [h, scratch]
  bv_omega

def returnEvents (base : Word) (initial : Arm64.State) : List InstructionObservation :=
  ⟨base + 140#64, base + 144#64, scratch initial, initial.sp - 96#64, []⟩ ::
    frameReturnEvents (base + 144#64) (initial.sp - 96#64) 96#64 (initial.readReg64 .lr)

private theorem releaseEvent (s : Arm64.State) :
    instructionObservation (addImm .sp .sp 96) s = ⟨s.pc, s.pc + 4#64, s.sp, s.sp + 96#64, []⟩ := by
  simp [instructionObservation, dataAccesses, addImm, Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.evalAddSub, addWithCarry64_add, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.State.writeReg64, Arm64.State.advancePC]

structure Transcript (base : Word) (initial : Arm64.State) (events : List InstructionObservation) : Prop where
  body : ∃ state seen, LoopTrace base initial 6 state seen ∧ events = seen ++ returnEvents base initial

attribute [local irreducible] runDecoded

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def stepsBound : Nat := loopSteps 6 + 8

theorem return_from_loop {base : Word} (c : Invocation base) {s : Arm64.State} {earlier : List InstructionObservation}
    (prior : LinkedExecution base c.cpu earlier s) (ready : LoopPosition base c.cpu s 6)
    (length : earlier.length = loopSteps 6) (transcript : LoopTrace base c.cpu 6 s earlier) :
    ∃ out events, LinkedExecution base c.cpu events out ∧ Return c.cpu out ∧ events.length = stepsBound ∧ Transcript base c.cpu events := by
  have atSpill := release_sp c ready.pointers.stack
  have aligned : ((s.sp + (96#12).zeroExtend 64) &&& 15#64 == 0#64) = true := by
    change (s.sp + 96#64 &&& 15#64 == 0#64) = true
    rw [atSpill, c.saveAligned]
    rfl
  have readable (i : Fin 12) : s.mem.canRead (s.sp + (96#12).zeroExtend 64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    change s.mem.canRead (s.sp + 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
    rw [atSpill, ← spill_base]
    apply prior.keeps_read
    apply caller_region_read _ _ (spill_valid c)
    · intro p h; exact c.readStack p (spill_inside c p h)
    · change _ ≤ 96; have := i.isLt; omega
  let released := releaseLocals s 96
  let out := runDecoded (callerLeave 96) s
  have releaseMemory : released.mem = s.mem := rfl
  have releaseStack : released.sp = c.cpu.sp - 96#64 := atSpill
  have result : out = restoreState released 96#64 := leave_caller s 96 aligned readable
  have initialSpill := (capture_effect c).memory
  have savedWords (i : Fin 12) :
      released.mem.read64 (released.sp + BitVec.ofNat 64 (8 * i.val)) = c.cpu.readReg64 (savedRegister i.val) := by
    rw [releaseMemory, releaseStack]
    have readSaved : s.mem.read64 (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
        (captured c.cpu).mem.read64 (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) := by
      apply read64_eq_of_cells
      intro j
      rw [← spill_base, BitVec.add_assoc, ← BitVec.ofNat_add]
      have bound : 8 * i.val + j.val < (spill c.cpu).bytes := by change _ < 96; have := i.isLt; have := j.isLt; omega
      exact ready.saved _ (caller_region_contains_offset _ (spill_valid c) _ bound)
    rw [readSaved, initialSpill, frameMem]
    exact writeWords_word _ _ _ 12 _ i.isLt (by decide)
  have outMemory : out.mem = s.mem := by rw [result]; rfl
  have outLive : out.status = .Running := by rw [result]; exact ready.live
  have outStack : out.sp = c.cpu.sp := by
    rw [result]
    change released.sp + 96#64 = c.cpu.sp
    rw [releaseStack, BitVec.sub_add_cancel]
  have outPC : out.pc = c.cpu.readReg64 .lr := by
    rw [result]
    exact savedWords (⟨1, by decide⟩ : Fin 12)
  have outSaved (i : Fin 12) : out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val) := by
    rw [result]
    exact (restored_register released 96#64 i).trans (savedWords i)
  have site : s.pc = base + BitVec.ofNat 64 Fragment.leave.offset := by simpa [Fragment.offset] using ready.pc
  obtain ⟨events, trace, exitLength, exitEventsExact⟩ := fragment_execution (f := .leave) site (prior.loaded c.placed .wrapper) outLive
  have zero : out.readReg64 .x0 = 0#64 :=
    ((Crypto.AES128CTR.ARM64.decoded_register_frame (fun n => decide (n = 0)) (callerLeave 96) s
      (by decide +kernel)).regs 0 rfl).trans (ready.zero (by decide))
  refine ⟨out, _, prior.append trace, ⟨?_, outPC, outStack, outLive, zero, outSaved, ?_⟩, ?_, ?_⟩
  · rw [outMemory]
    exact ready.pref.reference c.canonical
  · rw [outMemory]
    exact ready.pref.outside
  · have exitCount : events.length = 8 := exitLength
    rw [List.length_append, length, exitCount, stepsBound]
  · have alignRelease : released.spAligned = true := aligned
    have readRelease (i : Fin 12) : released.mem.canRead (released.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := readable i
    have restoration := restore_code_events released 96#64 alignRelease readRelease
    have returnedPC : released.pc = base + 144#64 := by
      change s.pc + 4#64 = _
      rw [site, BitVec.add_assoc]
      rfl
    have savedLink : released.mem.read64 (released.sp + 8#64) = c.cpu.readReg64 .lr := savedWords 1
    rw [savedLink, returnedPC, releaseStack] at restoration
    refine ⟨s, earlier, transcript, ?_⟩
    rw [exitEventsExact]
    have leaveEvents : decodedEvents (callerLeave 96) s = returnEvents base c.cpu := by
      change instructionObservation (addImm .sp .sp 96) s ::
        decodedEvents (restoreCode 96#64) (Crypto.ChaCha20.ARM64.execute (addImm .sp .sp 96) s) = _
      have scratchSp := atSpill
      rw [ready.pointers.stack] at scratchSp
      rw [releaseEvent, release_locals, site, ready.pointers.stack, scratchSp]
      change _ :: decodedEvents (restoreCode 96#64) released = _
      rw [restoration]
      simp [returnEvents, Fragment.offset, BitVec.add_assoc]
    exact congrArg (earlier ++ ·) leaveEvents


theorem linked_return {base : Word} (c : Invocation base) (baseAligned : base.toNat % 4 = 0) :
    ∃ out events, LinkedExecution base c.cpu events out ∧ Return c.cpu out ∧ events.length = stepsBound ∧ Transcript base c.cpu events := by
  obtain ⟨state, events, prior, ready, length, transcript⟩ := loop_complete c baseAligned
  exact return_from_loop c prior ready length transcript

end Crypto.BlsFp12Frobenius.ARM64
