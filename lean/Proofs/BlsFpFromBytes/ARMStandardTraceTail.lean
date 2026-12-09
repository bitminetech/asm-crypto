import Proofs.BlsFpFromBytes.ARMStandardReturn
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.BlsFpFromBytes.StandardARM64

open Arm64
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpCanonical.ARM64 (locals released release_effect release_aligned)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append restore_code_events frameReturnEvents
  restoreCode frameMem savedRegister writeWords_canWrite writeWords_canRead writeWords_word)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (writeWords)

def setupEvents (pc sp : Word) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, [⟨true, sp, 8⟩, ⟨true, sp + 8#64, 8⟩]⟩,
   ⟨pc + 4#64, pc + 8#64, sp, sp, [⟨true, sp + 16#64, 8⟩, ⟨true, sp + 24#64, 8⟩]⟩,
   ⟨pc + 8#64, pc + 12#64, sp, sp, [⟨true, sp + 32#64, 8⟩, ⟨true, sp + 40#64, 8⟩]⟩, ⟨pc + 12#64, pc + 16#64, sp, sp, []⟩,
   ⟨pc + 16#64, pc + 20#64, sp, sp, []⟩, ⟨pc + 20#64, pc + 24#64, sp, sp, []⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem setup_events_at (s : State) (aligned : s.spAligned = true)
    (write : ∀ i : Fin 6, s.mem.canWrite (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    decodedEvents validSetup s = setupEvents s.pc s.sp := by
  unfold State.spAligned at aligned
  have w0 : s.mem.canWrite s.sp 8 = true := by simpa using write 0
  have w1 : s.mem.canWrite (s.sp + 8#64) 8 = true := write 1
  have w2 : s.mem.canWrite (s.sp + 16#64) 8 = true := write 2
  have w3 : s.mem.canWrite (s.sp + 24#64) 8 = true := write 3
  have w4 : s.mem.canWrite (s.sp + 32#64) 8 = true := write 4
  have w5 : s.mem.canWrite (s.sp + 40#64) 8 = true := write 5
  simp [validSetup, setupEvents, decodedEvents, instructionObservation, dataAccesses, execInstWithSvc,
    execStp, execLogicalShift, execAddSubImm, evalLogical, evalAddSub, shiftVal, shift64,
    checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, evalAddrMode, Memory.writeSized,
    State.writeReg, State.readReg, State.writeReg64, State.readReg64, State.setPC, State.advancePC,
    State.setMem, Reg.x0, Reg.x1, Reg.x2, State.spAligned, aligned, w0, w1, w2, w3, w4, w5, BitVec.add_assoc]

theorem setup_events {base : Word} (c : Invocation base) (valid : c.valid) :
    decodedEvents validSetup (decided c.cpu) = setupEvents (base + 116#64) (locals c.cpu) := by
  have aligned : (decided c.cpu).spAligned = true := by
    unfold State.spAligned
    rw [decision_stack]
    simpa using c.localAligned
  have write (i : Fin 6) : (decided c.cpu).mem.canWrite ((decided c.cpu).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [decision_memory, decision_stack, frameMem, writeWords_canWrite]
    exact c.entryGrants.localWrite i
  rw [setup_events_at _ aligned write, decision_pc, if_pos valid, decision_stack]

def tailEvents (pc sp link : Word) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, []⟩, ⟨pc + 4#64, pc + 8#64, sp, sp + 48#64, []⟩] ++
  frameReturnEvents (pc + 8#64) (sp + 48#64) 96#64 link

set_option maxRecDepth 12000 in
private theorem tail_events_at (s : State) (code : BitVec 16)
    (align : (s.sp + 48#64) &&& 15#64 = 0#64)
    (read : ∀ i : Fin 12, s.mem.canRead (s.sp + 48#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    decodedEvents (tail code) s = tailEvents s.pc s.sp (s.mem.read64 (s.sp + 56#64)) := by
  let u := statusState s code
  let f := released u
  have split : tail code = ([.moveWide .W64 .MOVZ .x0 code 0] ++ [.addSubImm .W64 .ADD .sp .sp 48 false]) ++
      restoreCode 96#64 := rfl
  have aligned : f.spAligned = true := release_aligned _ rfl align
  have readable : ∀ i : Fin 12, f.mem.canRead (f.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := read
  have mark : instructionObservation (.moveWide .W64 .MOVZ .x0 code 0) s = ⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩ := by
    exact congrArg (fun t : State => (⟨s.pc, t.pc, s.sp, t.sp, []⟩ : InstructionObservation))
      (status_effect s code)
  have release : instructionObservation (.addSubImm .W64 .ADD .sp .sp 48 false) u =
      ⟨u.pc, u.pc + 4#64, u.sp, u.sp + 48#64, []⟩ := by
    exact congrArg (fun t : State => (⟨u.pc, t.pc, u.sp, t.sp, []⟩ : InstructionObservation))
      (release_effect u)
  rw [split, decodedEvents_append, decodedEvents_append, Crypto.Poly1305.ARM64.run_append, status_effect,
    release_effect, restore_code_events _ _ aligned readable]
  change [instructionObservation (.moveWide .W64 .MOVZ .x0 code 0) s] ++
    [instructionObservation (.addSubImm .W64 .ADD .sp .sp 48 false) u] ++
    frameReturnEvents f.pc f.sp 96#64 (f.mem.read64 (f.sp + 8#64)) = _
  rw [mark, release]
  simp only [tailEvents, u, f, statusState, released, State.setPC, State.writeReg64,
    Reg.x0, List.cons_append, List.nil_append, BitVec.add_assoc]
  rfl

private theorem frame_address (s : State) : locals s + 48#64 = s.sp - 96#64 := by
  simp only [locals, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl

set_option maxHeartbeats 3000000 in
theorem rejected_tail_events {base : Word} (c : Invocation base) (invalid : ¬ c.valid) :
    decodedEvents (tail 10) (decided c.cpu) = tailEvents (base + 180#64) (locals c.cpu) (c.cpu.readReg64 .lr) := by
  let s := c.cpu
  have place : (decided s).pc = base + 180#64 := by rw [decision_pc, if_neg invalid]
  have stack := decision_stack s
  have align : ((decided s).sp + 48#64) &&& 15#64 = 0#64 := by rw [stack, frame_address]; exact c.savedAligned
  have read (i : Fin 12) :
      (decided s).mem.canRead ((decided s).sp + 48#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [stack, decision_memory, local_address, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    unfold frameMem
    apply writeWords_canRead
    exact caller_region_read _ _ c.stackValid c.readStack _ 8
      (by change 32 + (48 + 8 * i.val) + 8 ≤ 176; have := i.isLt; omega)
  rw [tail_events_at _ _ align read]
  rw [← (tail_effect (decided s) 10 align read).pc]
  change tailEvents (decided s).pc (decided s).sp (rejection s).pc = _
  rw [(reject_effect c).returned, place, stack]

set_option maxHeartbeats 3000000 in
theorem accepted_tail_events {base : Word} {c : Invocation base} (ready : CallReady c) (output : Words)
    (memory : (multiplied c.cpu).mem = writeWords
      (Crypto.BlsFpMul.ARM64.frameMemory (called c.cpu)) (outputRegion c.cpu).base output)
    (childSP : (multiplied c.cpu).sp = locals c.cpu)
    (pc : (multiplied c.cpu).pc = base + 144#64) :
    decodedEvents (tail 0) (multiplied c.cpu) = tailEvents (base + 144#64) (locals c.cpu) (c.cpu.readReg64 .lr) := by
  let s := multiplied c.cpu
  have stack : s.sp = locals c.cpu := childSP
  have place : s.sp + 48#64 = c.cpu.sp - 96#64 := by rw [stack, frame_address]
  have align : (s.sp + 48#64) &&& 15#64 = 0#64 := by rw [place]; exact c.savedAligned
  have read (i : Fin 12) : s.mem.canRead (s.sp + 48#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [place]; exact frame_readable ready output memory i
  rw [tail_events_at _ _ align read, ← (tail_effect s 0 align read).pc]
  change tailEvents s.pc s.sp (finished c.cpu).pc = _
  rw [pc, stack, (return_frame ready output memory childSP).link]

end Crypto.BlsFpFromBytes.StandardARM64
