import Proofs.BlsG1Neg.X86Ready

namespace Crypto.BlsG1Neg.X86_64

open X86 Crypto.Baseline
open Crypto.BlsFpNeg (Words negateWords)
open Crypto.BlsFpNeg.X86_64 (memoryWords writeWords)
open Crypto.BlsG1Neg.ARM64 (coordinate coordinateRegion coordinate_valid coordinate_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.X86_64 (byteView byteView_read64 savedReg)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset pushedMemory frame_saved_word frame_saved_memory)

def answerY (s : Cpu) : Words := negateWords (memoryWords s (coordinate (source s) 1))

structure FpReturned {base : Val} (c : Invocation base) : Prop where
  pc : (afterFp c.cpu).rip = resume base
  stack : (afterFp c.cpu).regs.get .rsp = X86_64.stack c.cpu - 56#64
  live : (afterFp c.cpu).ms = none
  memory : byteView (afterFp c.cpu).mem = writeWords (byteView (called c.cpu).mem)
    (coordinate (destination c.cpu) 1) (answerY c.cpu)
  reference : Crypto.BlsFpNeg.Result (memoryWords c.cpu (coordinate (source c.cpu) 1)).bytes (answerY c.cpu).bytes

theorem fp_returned {base : Val} (c : Invocation base) (r : Ready c) : FpReturned c := by
  have picture : (⟨(called c.cpu).regs.get .rdi, 48⟩ : Region).Valid := by
    rw [r.destination]
    exact coordinate_valid c.destinationExtent 1
  have frame : (⟨(called c.cpu).regs.get .rsp, 8⟩ : Region).Valid := by
    rw [r.stack]
    exact c.call_slot
  have separated : (⟨(called c.cpu).regs.get .rdi, 48⟩ : Region).Disjoint
      ⟨(called c.cpu).regs.get .rsp, 8⟩ := by
    rw [r.destination, r.stack]
    exact fun p h => c.frameDestination p ⟨call_slot_inside h.2, coordinate_inside c.destinationExtent 1 h.1⟩
  have live := callee_serial (called c.cpu) r.live (by rw [r.pc]; exact r.pool) r.canonical
    (r.link.symm ▸ c.resume_canonical) picture frame separated
  have stack : (afterFp c.cpu).regs.get .rsp = X86_64.stack c.cpu - 56#64 := by
    change (execute Crypto.BlsFpNeg.X86_64.program (called c.cpu)).regs.get .rsp = _
    rw [live.stack, r.stack, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  have bytes := live.bytes
  have value := live.reference
  rw [r.input, r.destination] at bytes
  rw [r.input] at value
  exact ⟨live.returns.trans r.link, stack, live.live, bytes, value⟩

theorem FpReturned.preserved_cell {base p : Val} {c : Invocation base} (r : Ready c) (f : FpReturned c)
    (p₀ : Prepared c) (notPoint : ¬(Crypto.BlsG1Neg.ARM64.wholePoint (destination c.cpu)).Contains p)
    (notChildLink : ¬(⟨X86_64.stack c.cpu - 64#64, 8⟩ : Region).Contains p) :
    (byteView (afterFp c.cpu).mem).cells p = (byteView (pushedMemory c.cpu 6)).cells p := by
  have output (i : Fin 3) : ¬(coordinateRegion (destination c.cpu) i).Contains p :=
    fun h => notPoint (coordinate_inside c.destinationExtent i h)
  have zero : coordinate (destination c.cpu) 0 = destination c.cpu := BitVec.add_zero _
  rw [f.memory, writeWords, written_cells_outside (n := 6) _ (coordinate_valid c.destinationExtent 1) (output 1), r.memory,
    Crypto.ARM64.Imported.write64_cells_outside _ _ _ _
      (caller_outside_delta _ c.call_slot _ notChildLink),
    p₀.memory, writeCoordinate, written_cells_outside (n := 6) _ (coordinate_valid c.destinationExtent 2) (output 2),
    writeCoordinate, written_cells_outside (n := 6) _
      (by simpa only [coordinateRegion, zero] using coordinate_valid c.destinationExtent 0)
      (by simpa only [coordinateRegion, zero] using output 0)]

def complete (s : Cpu) : Cpu := execute afterCall (afterFp s)

theorem outer_link_unchanged {base : Val} (c : Invocation base) (p : Prepared c) (r : Ready c) (f : FpReturned c) :
    (afterFp c.cpu).mem.readSize .q ((afterFp c.cpu).regs.get .rsp + 56#64) = c.cpu.mem.readSize .q (stack c.cpu) := by
  rw [f.stack, BitVec.sub_add_cancel, byteView_read64, byteView_read64]
  apply read64_eq_of_cells
  intro i
  let location := stack c.cpu + BitVec.ofNat 64 i.val
  have link : (returnRegion c.cpu).Contains location := caller_region_contains_offset _ c.returnExtent _ i.isLt
  have shared : (scope base c.cpu).shared location := .inr (.inr (.inr (.inr link)))
  have no := c.separation location shared
  have transferred := f.preserved_cell r p (fun h => no (.inl h)) (fun h => no (.inr (call_slot_inside h)))
  change (byteView (afterFp c.cpu).mem).cells location = _
  rw [transferred, ← frame_saved_memory .key c.cpu]
  apply byte_view_cell
  exact Crypto.HMACSHA256.X86_64.frame_saved_outside .key c.cpu location
    (caller_outside_delta _ c.savedExtent _ (fun h => no (.inr (c.savedInside h))))

theorem finish {base : Val} (c : Invocation base) (p : Prepared c) (r : Ready c) (f : FpReturned c) :
    Returned (afterFp c.cpu) (complete c.cpu) :=
  frame_exit _ f.live ((outer_link_unchanged c p r f).symm ▸ c.returnCanonical)

end Crypto.BlsG1Neg.X86_64
