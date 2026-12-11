import Proofs.BlsFpFromBytes64.ARMBody

namespace Crypto.BlsFpFromBytes64.ARM64

open Arm64
open Crypto.Baseline Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Poly1305.ARM64 (Replay leave_caller releaseLocals fragment_replay checkStraightLine_permitted)
open Crypto.HMACSHA256.ARM64
  (frameMem savedRegister restoreState restored_register read64_eq_of_cells writeWords_word)

def completed (s : State) : State := runDecoded leave (afterSum s)

structure Completed {base : Word} (c : Invocation base) (before s : State) : Prop where
  value : (readWords s.mem (output c.cpu).base).value = representative (reference (inputAt c.cpu.mem (input c.cpu).base))
  pc : s.pc = c.cpu.readReg64 .lr
  sp : s.sp = c.cpu.sp
  live : s.status = .Running
  savedRegs : ∀ i : Fin 12, s.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)
  context : Context c.cpu s
  status : s.readReg64 .x0 = 0
  frameAligned : (releaseLocals before 144).spAligned = true
  frameRead : ∀ i : Fin 12, (releaseLocals before 144).mem.canRead
    ((releaseLocals before 144).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true
  frameLink : (releaseLocals before 144).mem.read64
    ((releaseLocals before 144).sp + 8#64) = c.cpu.readReg64 .lr
  frameSP : (releaseLocals before 144).sp = (saved c.cpu).base

set_option maxRecDepth 32768 in
set_option maxHeartbeats 7000000 in
theorem finish {base : Word} (c : Invocation base) {before : State} (body : BodyFinished c before) :
    Completed c before (runDecoded leave before) := by
  let released := releaseLocals before 144
  have atSaved : before.sp + (144#12).zeroExtend 64 = (saved c.cpu).base := by
    rw [body.stack, low_address, saved_address]
    change c.cpu.sp - 240#64 + 144#64 = c.cpu.sp - 96#64
    bv_omega
  have canRead (i : Fin 12) :
      before.mem.canRead (before.sp + (144#12).zeroExtend 64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [atSaved]
    exact body.context.read (caller_region_read _ _ (saved_valid c)
      (fun p hit => c.stackRead p (saved_inside c p hit)) _ _
      (by have := i.isLt; change _ ≤ 96; omega))
  have aligned : ((before.sp + (144#12).zeroExtend 64) &&& 15#64 == 0#64) = true := by
    rw [atSaved, saved_address]
    exact beq_iff_eq.mpr (aligned_sub _ _ (beq_iff_eq.mp c.alignedStack) (by decide))
  have state : runDecoded leave before = restoreState released 96#64 :=
    leave_caller _ _ aligned canRead
  have words (i : Fin 12) :
      released.mem.read64 (released.sp + BitVec.ofNat 64 (8 * i.val)) =
        c.cpu.readReg64 (savedRegister i.val) := by
    change before.mem.read64 (before.sp + (144#12).zeroExtend 64 + BitVec.ofNat 64 (8 * i.val)) = _
    rw [atSaved]
    have same : before.mem.read64 ((saved c.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
        (frameMem c.cpu 96#64).read64 ((saved c.cpu).base + BitVec.ofNat 64 (8 * i.val)) := by
      apply read64_eq_of_cells
      intro j
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact body.saved _ (caller_region_contains_offset _ (saved_valid c) _
        (by have := i.isLt; have := j.isLt; change _ < 96; omega))
    rw [same, saved_address, frameMem]
    exact writeWords_word _ _ _ 12 i.val i.isLt (by decide)
  have sameMemory : (runDecoded leave before).mem = before.mem := by rw [state]; rfl
  refine ⟨by simpa only [sameMemory] using body.value, ?_, ?_, ?_, ?_, ?_, ?_, aligned, canRead, words 1, atSaved⟩
  · rw [state]
    exact words 1
  · rw [state]
    change before.sp + (144#12).zeroExtend 64 + 96#64 = _
    rw [atSaved, saved_address, BitVec.sub_add_cancel]
  · rw [state]
    exact body.live
  · intro i
    rw [state]
    exact (restored_register _ _ i).trans (words i)
  · constructor
    · intro p; rw [sameMemory]; exact body.context.perm p
    · intro p n g; rw [sameMemory]; exact body.context.readable p n g
    · intro p a b; rw [sameMemory]; exact body.context.cells p a b
  · have preserved := Crypto.AES128CTR.ARM64.decoded_register_frame
      (fun r => r == 0) leave before (by decide +kernel)
    exact (preserved.regs 0#5 (by decide)).trans body.status

def Transcript (base : Word) (s : State) (events : List InstructionObservation) : Prop :=
  ∃ front tail, BodyTrace base s front ∧ Replay (imageAt base .wrapper) (afterSum s) leave tail (completed s) ∧
    events = front ++ tail

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem serial_run {base : Word} (c : Invocation base) :
    ∃ events, LinkedExecution (imageAt base) c.cpu events (completed c.cpu) ∧
      Completed c (afterSum c.cpu) (completed c.cpu) ∧ Transcript base c.cpu events := by
  obtain ⟨_, body, facts, trace⟩ := body_run c
  have result := finish c facts
  have loaded := body.keeps_code (c.loaded .wrapper)
  have checked := wrapper_fragments.2.2.2.2.2.1
  obtain ⟨_, tail⟩ := fragment_replay checked facts.pc loaded result.live
  have returning := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) tail
    (checkStraightLine_permitted checked)
  exact ⟨_, body.append returning, result, ⟨_, _, trace, tail, rfl⟩⟩

end Crypto.BlsFpFromBytes64.ARM64
