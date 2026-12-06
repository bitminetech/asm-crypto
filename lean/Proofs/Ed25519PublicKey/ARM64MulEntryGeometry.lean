import Proofs.Ed25519PublicKey.ARM64SnapshotSequence
import Proofs.Ed25519PublicKey.ARM64SnapshotRead
import Proofs.Ed25519PublicKey.ARM64NeutralPoint

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add address_delta)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem writeWords writeWords_outside)
open Crypto.Poly1305.ARM64 (enter_caller reserveLocals)

private theorem mulSaved_geometry (s : Arm64.State) (frame : SnapshotFrameGrant s) :
    (mulSaved s).sp = s.sp - 480#64 ∧ (mulSaved s).readReg64 .x0 = s.readReg64 .x0 ∧
      (mulSaved s).readReg64 .x1 = s.readReg64 .x1 ∧ (mulSaved s).mem = frameMem s 96#64 := by
  unfold mulSaved mulSave
  rw [enter_caller s 384#12 frame.aligned frame.frameAligned frame.write]
  constructor
  · change s.sp - 96#64 - 384#64 = _
    rw [BitVec.sub_sub]
    rfl
  · simp (config := {decide := true}) [enteredState, reserveLocals, Arm64.State.readReg64,
      Arm64.State.readReg, Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.advancePC,
      Arm64.State.setPC, Arm64.State.setMem, Arm64.RegFile.read, Arm64.RegFile.write]

private theorem pointer_setup (s : Arm64.State) :
    let out := runDecoded mulPointerCode s
    out.sp = s.sp ∧ out.readReg64 .x15 = s.sp ∧
      out.readReg64 .x19 = s.readReg64 .x0 ∧ out.readReg64 .x20 = s.readReg64 .x1 ∧ out.mem = s.mem := by
  simp (config := {decide := true}) [mulPointerCode, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLogicalShift, Arm64.evalLogical, Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add,
    Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg64, Arm64.State.readReg, Arm64.State.writeReg64,
    Arm64.State.writeReg, Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write]

private theorem saved_baseReg (s : Arm64.State) (frame : SnapshotFrameGrant s) :
    (mulSaved s).readReg64 .x2 = s.readReg64 .x2 := by
  unfold mulSaved mulSave
  rw [enter_caller s 384#12 frame.aligned frame.frameAligned frame.write]
  simp (config := {decide := true}) [enteredState, reserveLocals, Arm64.State.readReg64,
    Arm64.State.readReg, Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.advancePC,
    Arm64.State.setPC, Arm64.State.setMem, Arm64.RegFile.read, Arm64.RegFile.write]

private theorem pointer_baseReg (s : Arm64.State) :
    (runDecoded mulPointerCode s).readReg64 .x2 = s.readReg64 .x2 := by
  simp (config := {decide := true}) [mulPointerCode, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLogicalShift, Arm64.evalLogical, Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add,
    Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg64, Arm64.State.readReg, Arm64.State.writeReg64,
    Arm64.State.writeReg, Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write]

theorem mulPointers_geometry (s : Arm64.State) (frame : SnapshotFrameGrant s) :
    (mulPointers s).readReg64 .x15 = s.sp - 480#64 ∧ (mulPointers s).readReg64 .x2 = s.readReg64 .x2 ∧
      (mulPointers s).mem = frameMem s 96#64 := by
  have saved := mulSaved_geometry s frame
  have pointers := pointer_setup (mulSaved s)
  exact ⟨pointers.2.1.trans saved.1, (pointer_baseReg (mulSaved s)).trans (saved_baseReg s frame),
    pointers.2.2.2.2.trans saved.2.2.2⟩

private theorem base_copy_shape (s : Arm64.State) :
    snapshotPrefix (mulPointers s) .x2 256 4 = mulBaseSaved s :=
  snapshotPrefix_code _ _ _ _

set_option maxRecDepth 8192 in
theorem mulBaseSaved_geometry (s : Arm64.State) (frame : SnapshotFrameGrant s)
    (baseCopy : SnapshotSequenceGrant (mulPointers s) .x2 256) :
    (mulBaseSaved s).sp = s.sp - 480#64 ∧ (mulBaseSaved s).readReg64 .x15 = (mulBaseSaved s).sp ∧
      (mulBaseSaved s).readReg64 .x19 = s.readReg64 .x0 ∧ (mulBaseSaved s).readReg64 .x20 = s.readReg64 .x1 := by
  obtain ⟨sp, x0, x1, _⟩ := mulSaved_geometry s frame
  have pointers := pointer_setup (mulSaved s)
  have copied := snapshotPrefix_geometry (mulPointers s) .x2 256 (.inr rfl) baseCopy 4 (by decide)
  have scalar := snapshotPrefix_scalar (mulPointers s) .x2 256 (.inr rfl) baseCopy 4 (by decide)
  rw [base_copy_shape] at copied scalar
  exact ⟨copied.1.trans (pointers.1.trans sp), copied.2.1.trans (pointers.2.1.trans (pointers.1.symm.trans copied.1.symm)),
    copied.2.2.trans (pointers.2.2.1.trans x0), scalar.trans (pointers.2.2.2.1.trans x1)⟩

def MulNeutralGrant (s : Arm64.State) : Prop :=
  ∀ j : Fin 16, (mulBaseSaved s).mem.canWrite
    ((mulBaseSaved s).readReg64 .x15 + BitVec.ofNat 64 (8 * j.val)) 8 = true

theorem mulEntered_geometry (s : Arm64.State) (frame : SnapshotFrameGrant s)
    (baseCopy : SnapshotSequenceGrant (mulPointers s) .x2 256) (grants : MulNeutralGrant s) :
    (mulEntered s).sp = s.sp - 480#64 ∧ (mulEntered s).readReg64 .x19 = s.readReg64 .x0 ∧
      (mulEntered s).readReg64 .x20 = s.readReg64 .x1 := by
  have before := mulBaseSaved_geometry s frame baseCopy
  have neutral := neutralPrefix_effect (mulBaseSaved s) grants 4 (by decide)
  have written := mulIndex_effect (mulNeutral s)
  have shape : neutralPrefix (mulBaseSaved s) 4 = mulNeutral s := neutralPrefix_run _ _
  rw [shape] at neutral
  exact ⟨written.2.1.trans (neutral.2.2.1.trans before.1), written.2.2.2.2.trans (neutral.2.2.2.2.trans before.2.2.1),
    written.2.2.2.1.trans (neutral.2.2.2.1.trans before.2.2.2)⟩

private theorem aboveStack (sp : BitVec 64) (frame off : Nat) :
    sp + BitVec.ofNat 64 off = (sp - BitVec.ofNat 64 frame) + BitVec.ofNat 64 (frame + off) := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]

attribute [local irreducible] mulEntered mulSaved mulPointers mulBaseSaved mulNeutral

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem mulEntered_keepsAbove (s : Arm64.State) (frame : SnapshotFrameGrant s)
    (baseCopy : SnapshotSequenceGrant (mulPointers s) .x2 256) (grants : MulNeutralGrant s)
    (off : Nat) (small : off ≤ 1024) :
    let p := s.sp + BitVec.ofNat 64 off
    (mulEntered s).mem.cells p = s.mem.cells p := by
  let p := s.sp + BitVec.ofNat 64 off
  let first := mulPointers s
  let prepared := mulBaseSaved s
  have before := mulBaseSaved_geometry s frame baseCopy
  have saved := mulSaved_geometry s frame
  have ptr : first.readReg64 .x15 = s.sp - 480#64 := by
    unfold first mulPointers
    exact (pointer_setup (mulSaved s)).2.1.trans saved.1
  have source : prepared.readReg64 .x15 = s.sp - 480#64 := before.2.1.trans before.1
  have position : p = s.sp - 480#64 + BitVec.ofNat 64 (480 + off) := aboveStack s.sp 480 off
  have notCopied (i : Nat) (hi : i < 4) : 32 ≤ (p - snapshotDst first (256 + 32 * i)).toNat := by
    rw [snapshotDst, ptr, position, shifted_delta]
    have gap : ((BitVec.ofNat 12 (256 + 32 * i)).zeroExtend 64).toNat = 256 + 32 * i := by
      rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide : 12 ≤ 64),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have fits : (BitVec.ofNat 64 (480 + off)).toNat = 480 + off := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, gap, fits]; omega), gap, fits]
    omega
  have copy := snapshotPrefix_outside first .x2 256 (.inr rfl) baseCopy p 4 (by decide) notCopied
  rw [show snapshotPrefix first .x2 256 4 = prepared from base_copy_shape s] at copy
  have pointersMemory : first.mem = (mulSaved s).mem := by
    unfold first mulPointers
    exact (pointer_setup (mulSaved s)).2.2.2.2
  have savedGap : 96 ≤ (p - (s.sp - 96#64)).toNat := by
    rw [show p = (s.sp - 96#64) + BitVec.ofNat 64 (96 + off) from aboveStack s.sp 96 off,
      address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have spSlot : 128 ≤ (p - prepared.readReg64 .x15).toNat := by
    rw [source, position, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have beforeNeutral := neutralPrefix_effect prepared grants 4 (by decide)
  have shape : neutralPrefix prepared 4 = mulNeutral s := by
    unfold prepared mulNeutral
    exact neutralPrefix_run _ _
  rw [shape] at beforeNeutral
  have started : (mulEntered s).mem = (mulNeutral s).mem := by
    unfold mulEntered
    exact (mulIndex_effect (mulNeutral s)).1
  have cleared : (mulNeutral s).mem = writeWords prepared.mem (prepared.readReg64 .x15) neutralWordValue 16 :=
    beforeNeutral.1
  change (mulEntered s).mem.cells p = s.mem.cells p
  rw [started, cleared, writeWords_outside _ _ _ 16 _ spSlot, copy, pointersMemory, saved.2.2.2]
  exact writeWords_outside _ _ _ 12 _ savedGap

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem mulEntered_baseBinding (s : Arm64.State) (frame : SnapshotFrameGrant s)
    (baseCopy : SnapshotSequenceGrant (mulPointers s) .x2 256)
    (baseSeparate : SnapshotSourceSeparate (mulPointers s) .x2 256) (grants : MulNeutralGrant s) :
    pointAt (mulEntered s) ((mulEntered s).sp + 256#64) = pointAt (mulPointers s) ((mulPointers s).readReg64 .x2) := by
  let first := mulPointers s
  let prepared := mulBaseSaved s
  have early := mulSaved_geometry s frame
  have ptr : first.readReg64 .x15 = s.sp - 480#64 := by
    unfold first mulPointers
    exact (pointer_setup (mulSaved s)).2.1.trans early.1
  have geometry := mulEntered_geometry s frame baseCopy grants
  have ready := mulBaseSaved_geometry s frame baseCopy
  have capture := snapshotPrefix_point first .x2 256 (.inr rfl) baseCopy baseSeparate (by decide)
  rw [show snapshotPrefix first .x2 256 4 = prepared from base_copy_shape s, ptr] at capture
  have neutralShape : neutralPrefix prepared 4 = mulNeutral s := by
    unfold prepared mulNeutral
    exact neutralPrefix_run _ _
  have clear := neutralPrefix_effect prepared grants 4 (by decide)
  rw [neutralShape] at clear
  have cleared : (mulNeutral s).mem = writeWords prepared.mem (prepared.readReg64 .x15) neutralWordValue 16 := clear.1
  have started : (mulEntered s).mem = (mulNeutral s).mem := by
    unfold mulEntered
    exact (mulIndex_effect (mulNeutral s)).1
  have samePointer : (mulEntered s).sp = prepared.readReg64 .x15 :=
    geometry.1.trans ((ready.2.1.trans ready.1).symm)
  have base : (mulEntered s).sp + 256#64 = s.sp - 480#64 + 256#64 := by rw [geometry.1]
  rw [base, ← capture, ← base]
  apply pointAt_of_cells
  intro j
  rw [started, cleared]
  apply writeWords_outside _ _ _ 16
  rw [samePointer, BitVec.add_assoc, ← show BitVec.ofNat 64 256 = 256#64 from rfl, ← BitVec.ofNat_add, address_delta,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := j.isLt; omega)]
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem mulEntered_savedCell (s : Arm64.State) (frame : SnapshotFrameGrant s)
    (baseCopy : SnapshotSequenceGrant (mulPointers s) .x2 256) (grants : MulNeutralGrant s)
    (j : Fin 96) :
    let p := s.sp - 96#64 + BitVec.ofNat 64 j.val
    (mulEntered s).mem.cells p = (frameMem s 96#64).cells p := by
  let p := s.sp - 96#64 + BitVec.ofNat 64 j.val
  let first := mulPointers s
  let prepared := mulBaseSaved s
  have ptr := mulPointers_geometry s frame
  have before := mulBaseSaved_geometry s frame baseCopy
  have position : p = s.sp - 480#64 + BitVec.ofNat 64 (384 + j.val) := by
    unfold p
    rw [show 480#64 = 96#64 + 384#64 from rfl, ← BitVec.sub_sub, BitVec.ofNat_add,
      ← BitVec.add_assoc, BitVec.sub_add_cancel]
  have notCopied (i : Nat) (hi : i < 4) : 32 ≤ (p - snapshotDst first (256 + 32 * i)).toNat := by
    rw [snapshotDst, show first.readReg64 .x15 = _ from ptr.1, position, shifted_delta]
    have gap : ((BitVec.ofNat 12 (256 + 32 * i)).zeroExtend 64).toNat = 256 + 32 * i := by
      rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide : 12 ≤ 64),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have fits : (BitVec.ofNat 64 (384 + j.val)).toNat = 384 + j.val := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := j.isLt; omega)]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, gap, fits]; omega), gap, fits]
    omega
  have copy := snapshotPrefix_outside first .x2 256 (.inr rfl) baseCopy p 4 (by decide) notCopied
  rw [show snapshotPrefix first .x2 256 4 = prepared from base_copy_shape s] at copy
  have spSlot : 128 ≤ (p - prepared.readReg64 .x15).toNat := by
    rw [show prepared.readReg64 .x15 = s.sp - 480#64 from before.2.1.trans before.1,
      position, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := j.isLt; omega)]
    omega
  have beforeNeutral := neutralPrefix_effect prepared grants 4 (by decide)
  have shape : neutralPrefix prepared 4 = mulNeutral s := by
    unfold prepared mulNeutral
    exact neutralPrefix_run _ _
  rw [shape] at beforeNeutral
  have started : (mulEntered s).mem = (mulNeutral s).mem := by
    unfold mulEntered
    exact (mulIndex_effect (mulNeutral s)).1
  have cleared : (mulNeutral s).mem = writeWords prepared.mem (prepared.readReg64 .x15) neutralWordValue 16 :=
    beforeNeutral.1
  change (mulEntered s).mem.cells p = (frameMem s 96#64).cells p
  rw [started, cleared, writeWords_outside _ _ _ 16 _ spSlot, copy]
  exact congrArg (fun m : Arm64.Memory => m.cells p) ptr.2.2

end Crypto.Ed25519.PublicKey.ARM64
