import Proofs.BlsG2Uncompress.ARMHeaderBranches
import Proofs.BlsG2Uncompress.ARMReturn

namespace Crypto.BlsG2Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (runDecoded InstructionObservation caller_region_read)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (decodedEvents frameMem savedRegister writeWords_canRead writeWords_word)

private theorem rejection_decodes : Checked 0x2f0 returnFailure := failure_checked

private theorem saved_read {base : Address} (c : Invocation base) (i : Fin 12) :
    (frameMem c.cpu 96#64).canRead (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  have valid := regionSlice_valid (frame c.cpu) 1728 96 (frame_valid c) (by change 1728 + 96 ≤ 1824; decide)
  have inner := regionSlice_inside (frame c.cpu) 1728 96 (frame_valid c) (by change 1728 + 96 ≤ 1824; decide)
  have readable := caller_region_read c.cpu.mem (saveArea c.cpu) valid
    (fun p held => c.readFrame p (inner p held)) (8 * i.val) 8 (by
      change 8 * i.val + 8 ≤ 96
      have bound := i.isLt
      omega)
  rw [save_area] at readable
  exact writeWords_canRead _ _ _ _ _ _ readable

private theorem saved_register {base : Address} (c : Invocation base) (i : Fin 12) :
    (frameMem c.cpu 96#64).read64 (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.readReg64 (savedRegister i.val) :=
  writeWords_word c.cpu.mem (c.cpu.sp - 96#64) (fun j => c.cpu.readReg64 (savedRegister j))
    12 i.val i.isLt (by decide)

structure RejectedHeader {base : Address} (c : Invocation base) (out : State) : Prop where
  status : out.readReg64 .x0 = 10#64
  returns : out.pc = c.cpu.readReg64 .lr
  stack : out.sp = c.cpu.sp
  regs : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)
  running : out.status = .Running
  frame : ∀ p, ¬(frame c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

set_option maxRecDepth 15000 in
set_option maxHeartbeats 1400000 in
theorem reject_untouched {base : Address} (c : Invocation base) (entry : State)
    (pc : entry.pc = base + BitVec.ofNat 64 0x2f0)
    (stack : entry.sp = c.cpu.sp - 496#64) (live : entry.status = .Running)
    (memory : entry.mem = frameMem c.cpu 96#64)
    (loaded : (imageAt base .wrapper).CodeLoaded entry.mem) :
    LinkedExecution (imageAt base) entry (returnEvents entry.pc entry.sp (c.cpu.readReg64 .lr))
        (returned 10 entry) ∧ RejectedHeader c (returned 10 entry) := by
  have result := finish_effect 10 c.cpu entry stack c.alignedSP live
    (fun i => by rw [memory]; exact saved_read c i)
    (fun i => by rw [memory]; exact saved_register c i)
  have running : (runDecoded returnFailure entry).status = .Running := by
    rw [return_shapes.2]
    exact result.live
  obtain ⟨trace, replay, path⟩ := wrapper_segment rejection_decodes pc loaded running
  have done : runDecoded returnFailure entry = returned 10 entry := by rw [return_shapes.2]; rfl
  have seen : trace = returnEvents entry.pc entry.sp (c.cpu.readReg64 .lr) := by
    rw [Crypto.BlsG2Neg.ARM64.replay_observes replay, return_shapes.2, result.events]
  rw [done, seen] at path
  refine ⟨path, result.value, result.pc, result.stack, result.saved, result.live, ?_⟩
  intro p away
  rw [result.memory, memory]
  exact saved_exterior c p away

theorem reject_header {base : Address} (c : Invocation base)
    (invalid : (wireHeader c.cpu).getLsbD 7 = false) :
    ∃ out events, LinkedExecution (imageAt base) c.cpu events out ∧ RejectedHeader c out := by
  obtain ⟨entry, _, arrived, choice⟩ := classify_header c
  have chosen : entry.pc = base + BitVec.ofNat 64 0x2f0 := by
    rw [choice.pc]
    simp only [lane, invalid, Bool.false_eq_true, if_false, laneOffset]
  obtain ⟨tail, result⟩ := reject_untouched c entry chosen choice.stack choice.live
    (choice.memory.trans (head_effect c).memory) (arrived.keeps_code (c.loaded .wrapper))
  exact ⟨_, _, arrived.append tail, result⟩

#print axioms reject_untouched
#print axioms reject_header

end Crypto.BlsG2Uncompress.ARM64
