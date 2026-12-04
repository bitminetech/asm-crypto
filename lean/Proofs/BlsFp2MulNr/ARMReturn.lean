import Proofs.BlsFp2MulNr.ARMResult

namespace Crypto.BlsFp2MulNr.ARM64

open Crypto.X25519.Add (Word)
open Crypto.ARM64.Imported (runDecoded caller_region_contains_offset caller_outside_delta)
open Crypto.BlsFp12Conjugate (slice_valid slice_inside slices_disjoint copied_outside copyWords)
open Crypto.BlsFpNeg.ARM64 (writeWords)
open Crypto.Poly1305.ARM64 (callerLeave leave_caller releaseLocals)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister restored_register read64_eq_of_cells
  writeWords_outside writeWords_word writeWords_canRead)

set_option maxRecDepth 18000

def complete (s : Arm64.State) := runDecoded (callerLeave 48) (afterCopy s)

structure ReturnAccess (s : Arm64.State) : Prop where
  live : s.status = .Running
  align : ((s.sp - 96#64) &&& 15#64 == 0#64) = true
  reads : ∀ i : Fin 12, s.mem.canRead (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true

structure ABI (s : Arm64.State) : Prop where
  returns : (complete s).pc = s.readReg64 .lr
  sp : (complete s).sp = s.sp
  running : (complete s).status = .Running
  saved : ∀ i : Fin 12, (complete s).readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  memory : (complete s).mem = (afterCopy s).mem

theorem release_stack (s : Arm64.State) (c : CopiedResult s) :
    (afterCopy s).sp + 48#64 = s.sp - 96#64 := by
  rw [c.stack, temporary]
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, show -144#64 + 48#64 = -96#64 by decide]

attribute [local irreducible] afterAdd afterCopy

set_option maxHeartbeats 2600000 in
theorem copy_outside (s : Arm64.State) (b : Boundary s) (p : Added s) (c : CopiedResult s) (addr : Word)
    (awayTemp : ¬(field (temporary s)).Contains addr)
    (awayResult : ¬(extension (output s)).Contains addr) :
    (afterCopy s).mem.cells addr = (frameMem s 96#64).cells addr := by
  have highValid : (field (output s + 48#64)).Valid :=
    slice_valid _ 48 48 b.outputs (by change 48+48 ≤ 96; decide) (by decide)
  have highAway : ¬(field (output s + 48#64)).Contains addr := fun hit =>
    awayResult (slice_inside _ 48 48 b.outputs (by change 48+48 ≤ 96; decide) (by decide) _ hit)
  have lowValid : (field (output s)).Valid := low_slice (output s) ▸
    slice_valid _ 0 48 b.outputs (by change 0+48 ≤ 96; decide) (by decide)
  have lowAway : ¬(field (output s)).Contains addr := fun hit =>
    awayResult (slice_inside _ 0 48 b.outputs (by change 0+48 ≤ 96; decide) (by decide) _ ((low_slice _).symm ▸ hit))
  have scratchValid : (field (temporary s)).Valid := scratch_slice s ▸
    slice_valid _ 0 48 b.stackValid (by change 0+48 ≤ 144; decide) (by decide)
  rw [c.memory]
  have copied := copied_outside (afterAdd s).mem (output s) (temporary s) 6 lowValid addr lowAway
  apply copied.trans
  rw [p.memory]
  exact (writeWords_outside _ _ _ 6 addr (caller_outside_delta _ highValid addr highAway)).trans
    (writeWords_outside _ _ _ 6 addr (caller_outside_delta _ scratchValid addr awayTemp))

theorem saved_word (s : Arm64.State) (b : Boundary s) (p : Added s) (c : CopiedResult s) (i : Fin 12) :
    (afterCopy s).mem.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8*i.val)) = s.readReg64 (savedRegister i.val) := by
  have same : (afterCopy s).mem.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8*i.val)) =
      (frameMem s 96#64).read64 (s.sp - 96#64 + BitVec.ofNat 64 (8*i.val)) := by
    apply read64_eq_of_cells _
    intro j
    let addr := s.sp - 96#64 + BitVec.ofNat 64 (8*i.val) + BitVec.ofNat 64 j.val
    have validFrame : (frame s).Valid :=
      slice_valid _ 48 96 b.stackValid (by change 48+96 ≤ 144; decide) (by decide)
    have held : (frame s).Contains addr := by
      change (frame s).Contains (s.sp - 96#64 + BitVec.ofNat 64 (8*i.val) + BitVec.ofNat 64 j.val)
      rw [← frame_base, BitVec.add_assoc, ← BitVec.ofNat_add]
      have fit : 8*i.val + j.val < 96 := by have := i.isLt; have := j.isLt; omega
      exact caller_region_contains_offset _ validFrame _ fit
    have inside := slice_inside _ 48 96 b.stackValid (by change 48+96 ≤ 144; decide) (by decide) _ held
    have apart := slices_disjoint (stack s) 0 48 48 96 b.stackValid (by decide)
      (by change 48+96 ≤ 144; decide) (by decide) (by decide)
    exact copy_outside s b p c addr (fun h => apart addr ⟨(scratch_slice s).symm ▸ h, held⟩)
      (fun h => b.stackOutput addr ⟨inside, h⟩)
  exact same.trans (writeWords_word _ _ _ 12 i.val i.isLt (by decide))

set_option maxHeartbeats 2600000 in
theorem serial_abi (s : Arm64.State) (b : Boundary s) (a : ReturnAccess s) (p : Added s)
    (c : CopiedResult s) : ABI s := by
  let ready := afterCopy s
  have sp : ready.sp + 48#64 = s.sp - 96#64 := release_stack s c
  have aligned : ((ready.sp + (48#12).zeroExtend 64) &&& 15#64 == 0#64) = true := by
    change ((ready.sp + 48#64) &&& 15#64 == 0#64) = true
    rw [sp]
    exact a.align
  have readable : ∀ i : Fin 12,
      ready.mem.canRead (ready.sp + (48#12).zeroExtend 64 + BitVec.ofNat 64 (8*i.val)) 8 = true := by
    intro i
    change (afterCopy s).mem.canRead (ready.sp + 48#64 + BitVec.ofNat 64 (8*i.val)) 8 = true
    rw [sp, c.memory, p.memory]
    exact writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _
      (writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ (a.reads i))))
  have restored := leave_caller ready 48 aligned readable
  have released : (releaseLocals ready 48).sp = s.sp - 96#64 := sp
  have saveRead (i : Fin 12) : (releaseLocals ready 48).mem.read64
      ((releaseLocals ready 48).sp + BitVec.ofNat 64 (8*i.val)) = s.readReg64 (savedRegister i.val) := by
    rw [released]
    exact saved_word s b p c i
  constructor
  · unfold complete
    rw [restored]
    exact saveRead 1
  · unfold complete
    rw [restored]
    change (releaseLocals ready 48).sp + 96#64 = s.sp
    rw [released, BitVec.sub_add_cancel]
  · unfold complete
    rw [restored]
    exact c.live.trans a.live
  · intro i
    unfold complete
    rw [restored]
    exact (restored_register _ _ i).trans (saveRead i)
  · unfold complete
    rw [restored]
    rfl

end Crypto.BlsFp2MulNr.ARM64
