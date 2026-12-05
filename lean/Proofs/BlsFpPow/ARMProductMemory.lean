import Proofs.BlsFpPow.ARMProductOperands

namespace Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpMul.ARM64 (frameMemory saveWord)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.Kzg.FrInverse.ARM64 (subregion_member)

private theorem frame_keeps {base : Word} (c : Invocation base) {s : State} (w : WorkingMemory c s)
    (p : Word) (outside : ¬(calleeArea c.cpu).Contains p) :
    (frameMemory s).cells p = s.mem.cells p := by
  have pos : s.sp - 32#64 = (calleeArea c.cpu).base := by rw [w.stack, callee_top]
  unfold frameMemory
  rw [pos]
  exact writeWords_outside _ _ _ 4 _ (caller_outside_delta _ c.callee_valid _ outside)

theorem product_keeps {base : Word} (c : Invocation base) {s out : State} (w : WorkingMemory c s)
    {value : Words} (result : ProductResult s out value) (destination : Slot)
    (address : s.readReg64 .x0 = (slot c.cpu destination).base) (p : Word)
    (outsideDestination : ¬(slot c.cpu destination).Contains p)
    (outsideChild : ¬(calleeArea c.cpu).Contains p) : out.mem.cells p = s.mem.cells p := by
  rw [result.memory, address]
  exact (write_words_outside (frameMemory s) (slot c.cpu destination).base value
    (slot_valid c destination) p outsideDestination).trans (frame_keeps c w p outsideChild)

theorem product_outside_stack {base : Word} (c : Invocation base) {s out : State} (w : WorkingMemory c s)
    {value : Words} (result : ProductResult s out value) (destination : Slot)
    (address : s.readReg64 .x0 = (slot c.cpu destination).base) (p : Word)
    (outside : ¬(fullStack c.cpu).Contains p) : out.mem.cells p = c.cpu.mem.cells p := by
  have notDest : ¬(slot c.cpu destination).Contains p := fun h => outside (slot_in_stack c destination h)
  have notChild : ¬(calleeArea c.cpu).Contains p := fun h =>
    outside (subregion_member c.validStack (by change 0 + 32 ≤ 944; decide) h)
  exact (product_keeps c w result destination address p notDest notChild).trans (w.sameOutsideStack p outside)

theorem product_keeps_slot {base : Word} (c : Invocation base) {s out : State} (w : WorkingMemory c s)
    {value : Words} (result : ProductResult s out value) (destination source : Slot)
    (address : s.readReg64 .x0 = (slot c.cpu destination).base)
    (separate : (slot c.cpu destination).Disjoint (slot c.cpu source)) :
    readWords out.mem (slot c.cpu source).base = readWords s.mem (slot c.cpu source).base := by
  apply read_words_of_cells _ _ _ (slot_valid c source) (by change 48 ≤ 48; decide)
  intro p here
  exact product_keeps c w result destination address p (fun dst => separate p ⟨dst, here⟩)
    (fun child => callee_slot c source p ⟨child, here⟩)

theorem product_value {s out : State} {value : Words} (result : ProductResult s out value) :
    readWords out.mem (s.readReg64 .x0) = value := by
  rw [result.memory, read_store]

end Crypto.BlsFpPow.ARM64
