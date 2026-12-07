import Proofs.BlsFp2Sqrt.ARMStart
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (callerLeave leave_caller releaseLocals release_locals
  checkStraightLine checkStraightLine_permitted fragment_replay addImm)
open Crypto.HMACSHA256.ARM64 (restoreState restored_register read64_eq_of_cells savedRegister
  writeWords_word frameMem decodedEvents restore_code_events frameReturnEvents)

def leave : List Instr := callerLeave 192

def released (s : State) : State := releaseLocals s 192

def completed (s : State) : State := runDecoded leave s

theorem epilogue_code : checkStraightLine wrapperImage 468 leave = true := by decide +kernel

structure Returned (origin before : State) : Prop where
  memory : (completed before).mem = before.mem
  pc : (completed before).pc = origin.readReg64 .lr
  sp : (completed before).sp = origin.sp
  live : (completed before).status = .Running
  status : (completed before).readReg64 .x0 = before.readReg64 .x0
  savedWords : ∀ i : Fin 12,
    (completed before).readReg64 (savedRegister i.val) = origin.readReg64 (savedRegister i.val)
  observations : decodedEvents leave before =
    ⟨before.pc, before.pc + 4#64, before.sp, before.sp + 192#64, []⟩ ::
      frameReturnEvents (before.pc + 4#64) (before.sp + 192#64) 96#64 (origin.readReg64 .lr)

structure ReturnContext (base : Address) (origin now : State) : Prop where
  loaded : (imageAt base .wrapper).CodeLoaded now.mem
  read : ∀ p, origin.mem.canRead p 1 = true → now.mem.canRead p 1 = true
  saved : ∀ p, (savedArea origin).Contains p → now.mem.cells p = (captured origin).mem.cells p

theorem Context.for_return {base : Address} {origin now : State}
    (c : Context base origin now) : ReturnContext base origin now :=
  ⟨c.loaded .wrapper, c.read, c.saved⟩

theorem return_effect {base : Address} (c : Invocation base) {s : State}
    (work : s.sp = (workArea c.cpu).base) (live : s.status = .Running)
    (ctx : ReturnContext base c.cpu s) : Returned c.cpu s := by
  have stack : (released s).sp = c.cpu.sp - 96#64 := by
    change s.sp + 192#64 = _
    rw [work, work_base]
    bv_omega
  have spReady : (released s).spAligned = true := by
    rw [State.spAligned, stack,
      Crypto.BlsFpToBytes.ARM64.stack_aligned_sub c.cpu.sp 96#64 (eq_of_beq c.alignedSP) (by decide)]
    decide
  have canRead (i : Fin 12) : (released s).mem.canRead ((released s).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    change s.mem.canRead _ 8 = true
    rw [stack, ← saved_base]
    exact caller_region_read _ _ (saved_valid c)
      (fun p hit => ctx.read p (c.readStack p (saved_inside c p hit))) _ _
      (by change _ ≤ 96; have := i.isLt; omega)
  have capture := capture_effect c
  have original (i : Fin 12) : (released s).mem.read64 ((released s).sp + BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.readReg64 (savedRegister i.val) := by
    change s.mem.read64 _ = _
    rw [stack]
    have word : s.mem.read64 (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
        (frameMem c.cpu 96#64).read64 (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) := by
      apply read64_eq_of_cells
      intro j
      rw [← saved_base, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [← capture.memory]
      exact ctx.saved _ (caller_region_contains_offset _ (saved_valid c) (8 * i.val + j.val)
        (by change _ < 96; have := i.isLt; have := j.isLt; omega))
    rw [word, frameMem]
    exact writeWords_word _ _ _ 12 i.val i.isLt (by decide)
  have restored : completed s = restoreState (released s) 96#64 := leave_caller s 192 spReady canRead
  have events : decodedEvents leave s =
      ⟨s.pc, s.pc + 4#64, s.sp, s.sp + 192#64, []⟩ ::
        frameReturnEvents (s.pc + 4#64) (s.sp + 192#64) 96#64 (c.cpu.readReg64 .lr) := by
    change instructionObservation (addImm .sp .sp 192) s ::
      decodedEvents (Crypto.HMACSHA256.ARM64.restoreCode 96#64)
        (execInstWithSvc noSyscalls (addImm .sp .sp 192) s) = _
    have release : execInstWithSvc noSyscalls (addImm .sp .sp 192) s = released s := release_locals _ _
    rw [release, restore_code_events _ _ spReady canRead]
    rw [show (released s).mem.read64 ((released s).sp + 8#64) = c.cpu.readReg64 .lr from original ⟨1, by decide⟩]
    unfold instructionObservation
    rw [release]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, events⟩
  · rw [restored]; rfl
  · rw [restored]; exact original ⟨1, by decide⟩
  · rw [restored]
    change (released s).sp + 96#64 = c.cpu.sp
    rw [stack, BitVec.sub_add_cancel]
  · rw [restored]; exact live
  · rw [restored]; rfl
  · intro i
    rw [restored]
    exact (restored_register _ _ i).trans (original i)

theorem return_run {base : Address} (c : Invocation base) {s : State}
    (pc : s.pc = base + 468#64) (work : s.sp = (workArea c.cpu).base)
    (live : s.status = .Running) (ctx : ReturnContext base c.cpu s) :
    ∃ trace, LinkedExecution (imageAt base) s trace (completed s) ∧ Returned c.cpu s ∧
      trace = decodedEvents leave s := by
  have returned := return_effect c work live ctx
  obtain ⟨trace, replay⟩ := fragment_replay epilogue_code pc ctx.loaded returned.live
  exact ⟨trace, replay_linked (routine := Image.wrapper) replay
    (checkStraightLine_permitted epilogue_code), returned, replay.decoded_events⟩

end Crypto.BlsFp2Sqrt.ARM64
