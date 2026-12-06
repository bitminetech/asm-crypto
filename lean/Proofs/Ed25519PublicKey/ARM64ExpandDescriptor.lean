import Proofs.Ed25519PublicKey.ARM64CallerExpandData
import Proofs.Ed25519PublicKey.ARM64SnapshotRead

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add address_delta)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords writeWords_word writeWords_outside)
open Crypto.Poly1305.ARM64 (run_append enter_caller reserveLocals)
open Crypto.Reference.SHA512Block (Word)

private def headerWord (i : Nat) : Word := if i = 0 then 56 else if i = 1 then 24 else 32

structure ExpandHeaderGrant (s : Arm64.State) : Prop where
  aligned : s.spAligned = true
  write : ∀ i : Fin 3, s.mem.canWrite (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem expandHeader_effect (s : Arm64.State) (grant : ExpandHeaderGrant s) :
    let out := runDecoded expandDescriptorHeader s
    out.sp = s.sp ∧ out.readReg64 .x1 = s.readReg64 .x1 ∧ out.mem = writeWords s.mem s.sp headerWord 3 := by
  have aligned := grant.aligned
  unfold Arm64.State.spAligned at aligned
  have a : s.mem.canWrite s.sp 8 = true := by simpa using grant.write 0
  have b : s.mem.canWrite (s.sp + 8#64) 8 = true := grant.write 1
  have c : s.mem.canWrite (s.sp + 16#64) 8 = true := grant.write 2
  constructor <;> simp (config := {decide := true}) [expandDescriptorHeader, runDecoded,
    Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
    Arm64.execMoveWide, Arm64.execStp, Arm64.execStr, Arm64.evalAddrMode, Arm64.State.spAligned,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.State.readReg,
    Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
    Arm64.State.setMem, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Memory.writeSized,
    writeWords, headerWord, aligned, a, b, c]

def expandPayloadEntry (s : Arm64.State) : Arm64.State :=
  runDecoded [.addSubImm .W64 .ADD .x15 .sp 0#12 false] (expandHeader s)

theorem expandPayloadEntry_effect (s : Arm64.State) :
    let before := expandHeader s
    let out := expandPayloadEntry s
    out.sp = before.sp ∧ out.readReg64 .x15 = before.sp ∧ out.readReg64 .x1 = before.readReg64 .x1 ∧ out.mem = before.mem := by
  unfold expandPayloadEntry
  have any (before : Arm64.State) :
      let out := runDecoded [.addSubImm .W64 .ADD .x15 .sp 0#12 false] before
      out.sp = before.sp ∧ out.readReg64 .x15 = before.sp ∧ out.readReg64 .x1 = before.readReg64 .x1 ∧ out.mem = before.mem := by
    simp (config := {decide := true}) [runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm,
      Arm64.evalAddSub, addWithCarry64_add, Arm64.State.readReg64, Arm64.State.readReg,
      Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write]
  exact any (expandHeader s)

theorem expandPayload_shape (s : Arm64.State) :
    expandPayload s = runDecoded (snapshotCoordinate .x1 0 24) (expandPayloadEntry s) := by
  unfold expandPayload expandPayloadEntry
  have code : expandDescriptorPayload = [.addSubImm .W64 .ADD .x15 .sp 0#12 false] ++ snapshotCoordinate .x1 0 24 := rfl
  rw [code, run_append]

theorem expandPayload_stack (s : Arm64.State) (grant : CoordinateSnapshotGrant (expandPayloadEntry s) .x1 0 24) :
    (expandPayload s).sp = (expandPayloadEntry s).sp := by
  rw [expandPayload_shape]
  exact (snapshotCoordinate_effect (expandPayloadEntry s) .x1 0 24 (.inl rfl) grant).stack

theorem expandArgumentMemory (windows : Bool) (s : Arm64.State) :
    (expandSHAEntry windows s).mem = (expandPayload s).mem := by
  have args (t : Arm64.State) : (runDecoded expandHashArgs t).mem = t.mem := rfl
  have link (t : Arm64.State) : (runDecoded [expandCall windows] t).mem = t.mem := by cases windows <;> rfl
  exact (link (expandCallSite s)).trans (args (expandPayload s))

theorem expandArgumentDescriptor (windows : Bool) (s : Arm64.State) :
    (expandSHAEntry windows s).readReg64 .x0 = (expandPayload s).sp := by
  have args (cpu : Arm64.State) : (runDecoded expandHashArgs cpu).readReg64 .x0 = cpu.sp := by
    simp (config := {decide := true}) [expandHashArgs, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm,
      Arm64.evalAddSub, addWithCarry64_add, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      Arm64.State.readReg64, Arm64.State.readReg, Arm64.State.writeReg64, Arm64.State.writeReg,
      Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write]
  have link (t : Arm64.State) : (runDecoded [expandCall windows] t).readReg64 .x0 = t.readReg64 .x0 := by
    cases windows <;> rfl
  exact (link (expandCallSite s)).trans (args (expandPayload s))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem expandDescriptorPayload_read (windows : Bool) (s : Arm64.State)
    (grant : CoordinateSnapshotGrant (expandPayloadEntry s) .x1 0 24) (i : Fin 32) :
    let out := expandSHAEntry windows s
    let before := expandPayloadEntry s
    out.mem.read8 (out.readReg64 .x0 + 24#64 + BitVec.ofNat 64 i.val) =
      before.mem.read8 (before.readReg64 .x1 + BitVec.ofNat 64 i.val) := by
  let before := expandPayloadEntry s
  have actual := snapshotCoordinate_effect before .x1 0 24 (.inl rfl) grant
  have state := expandPayload_shape s
  have dest : snapshotDst before 24 = (expandPayload s).sp + 24#64 := by
    rw [snapshotDst, state, actual.stack]
    have setup := expandPayloadEntry_effect s
    rw [show before.readReg64 .x15 = _ from setup.2.1, show before.sp = _ from setup.1]
    rfl
  have src : snapshotSrc before .x1 0 = before.readReg64 .x1 := by
    unfold snapshotSrc
    rw [show (BitVec.ofNat 12 0).zeroExtend 64 = 0#64 from rfl, BitVec.add_zero]
  dsimp only
  rw [expandArgumentDescriptor, expandArgumentMemory, ← dest,
    show (expandPayload s).mem = _ from (congrArg Arm64.State.mem state).trans actual.memory, src]
  exact copiedCoordinate_byte before _ _ i

theorem expandArgumentStack (windows : Bool) (s : Arm64.State) :
    (expandSHAEntry windows s).sp = (expandPayload s).sp := by
  have args (t : Arm64.State) : (runDecoded expandHashArgs t).sp = t.sp := rfl
  have link (t : Arm64.State) : (runDecoded [expandCall windows] t).sp = t.sp := by cases windows <;> rfl
  exact (link (expandCallSite s)).trans (args (expandPayload s))

private theorem headerReadAfterPayload (s : Arm64.State)
    (grant : CoordinateSnapshotGrant (expandPayloadEntry s) .x1 0 24) (word : Fin 3) :
    (expandPayload s).mem.read64 ((expandPayloadEntry s).sp + BitVec.ofNat 64 (8 * word.val)) =
      (expandPayloadEntry s).mem.read64 ((expandPayloadEntry s).sp + BitVec.ofNat 64 (8 * word.val)) := by
  let initial := expandPayloadEntry s
  have pre := expandPayloadEntry_effect s
  have actual := snapshotCoordinate_effect initial .x1 0 24 (.inl rfl) grant
  have dest : snapshotDst initial 24 = initial.sp + 24#64 := by
    rw [snapshotDst, show initial.readReg64 .x15 = _ from pre.2.1, ← show initial.sp = _ from pre.1]
    rfl
  apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
  intro j
  rw [expandPayload_shape, actual.memory, copyAsWords]
  apply Crypto.HMACSHA256.ARM64.writeWords_outside
  rw [dest, BitVec.add_assoc, ← BitVec.ofNat_add, shifted_delta, BitVec.toNat_sub]
  have fit : (BitVec.ofNat 64 (8 * word.val + j.val)).toNat = 8 * word.val + j.val :=
    Nat.mod_eq_of_lt (by have := j.isLt; have := word.isLt; omega)
  rw [fit]
  change 32 ≤ (2^64 - 24 + (8 * word.val + j.val)) % 2^64
  rw [Nat.mod_eq_of_lt (by have := j.isLt; have := word.isLt; omega)]
  omega

set_option maxRecDepth 8192 in
private theorem expandDescriptorWord (windows : Bool) (s : Arm64.State) (head : ExpandHeaderGrant (expandSaved s))
    (payload : CoordinateSnapshotGrant (expandPayloadEntry s) .x1 0 24) (word : Fin 3) :
    (expandSHAEntry windows s).mem.read64 ((expandSHAEntry windows s).readReg64 .x0 + BitVec.ofNat 64 (8 * word.val)) =
      headerWord word.val := by
  let before := expandPayloadEntry s
  have prep := expandPayloadEntry_effect s
  have header := expandHeader_effect (expandSaved s) head
  have beforeSP : before.sp = (expandSaved s).sp := prep.1.trans header.1
  have beforeMem : before.mem = writeWords (expandSaved s).mem (expandSaved s).sp headerWord 3 := prep.2.2.2.trans header.2.2
  rw [expandArgumentMemory, expandArgumentDescriptor, expandPayload_stack s payload, headerReadAfterPayload s payload word,
    show (expandPayloadEntry s).mem = _ from beforeMem, show (expandPayloadEntry s).sp = _ from beforeSP]
  exact writeWords_word _ _ _ 3 word.val word.isLt (by decide)

theorem expandDescriptorOffset (windows : Bool) (s : Arm64.State) (head : ExpandHeaderGrant (expandSaved s))
    (payload : CoordinateSnapshotGrant (expandPayloadEntry s) .x1 0 24) :
    (expandSHAEntry windows s).mem.read64 ((expandSHAEntry windows s).readReg64 .x0 + 8#64) = 24#64 :=
  expandDescriptorWord windows s head payload ⟨1, by decide⟩

theorem expandDescriptorLength (windows : Bool) (s : Arm64.State) (head : ExpandHeaderGrant (expandSaved s))
    (payload : CoordinateSnapshotGrant (expandPayloadEntry s) .x1 0 24) :
    (expandSHAEntry windows s).mem.read64 ((expandSHAEntry windows s).readReg64 .x0 + 16#64) = 32#64 :=
  expandDescriptorWord windows s head payload ⟨2, by decide⟩

set_option maxRecDepth 8192 in
theorem expandSHAEntry_afterSave (windows : Bool) (s : Arm64.State)
    (aligned : s.spAligned = true) (slotAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (write : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (head : ExpandHeaderGrant (expandSaved s))
    (payload : CoordinateSnapshotGrant (expandPayloadEntry s) .x1 0 24)
    (p : Word)
    (beforeHeader : 24 ≤ (p - (s.sp - 160#64)).toNat)
    (beforeCopy : 32 ≤ (p - (s.sp - 160#64 + 24#64)).toNat) :
    (expandSHAEntry windows s).mem.cells p = (expandSaved s).mem.cells p := by
  let saved := expandSaved s
  let before := expandPayloadEntry s
  have savedSP : saved.sp = s.sp - 160#64 := by
    unfold saved expandSaved expandSave
    rw [enter_caller s _ aligned slotAligned write]
    change s.sp - 96#64 - 64#64 = s.sp - 160#64
    rw [BitVec.sub_sub]
    rfl
  have formed := expandHeader_effect saved head
  have beforeArgs := expandPayloadEntry_effect s
  have headMem : before.mem = writeWords saved.mem saved.sp headerWord 3 :=
    beforeArgs.2.2.2.trans formed.2.2
  have headKept : before.mem.cells p = saved.mem.cells p := by
    rw [headMem, savedSP]
    exact writeWords_outside _ _ _ 3 _ beforeHeader
  have dst : snapshotDst before 24 = s.sp - 160#64 + 24#64 := by
    rw [snapshotDst, show before.readReg64 .x15 = (expandHeader s).sp from beforeArgs.2.1,
      show (expandHeader s).sp = saved.sp from formed.1, savedSP]
    rfl
  have actual := snapshotCoordinate_effect before .x1 0 24 (.inl rfl) payload
  have copied : (expandPayload s).mem =
      copiedCoordinate before (snapshotSrc before .x1 0) (snapshotDst before 24) :=
    (congrArg Arm64.State.mem (expandPayload_shape s)).trans actual.memory
  have copyKept : (expandPayload s).mem.cells p = before.mem.cells p := by
    rw [copied, copyAsWords, dst]
    exact writeWords_outside _ _ _ 4 _ beforeCopy
  exact (congrArg (fun m : Arm64.Memory => m.cells p) (expandArgumentMemory windows s)).trans
    (copyKept.trans headKept)

set_option maxRecDepth 8192 in
theorem expandSHAEntry_keepsOutside (windows : Bool) (s : Arm64.State)
    (aligned : s.spAligned = true) (slotAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (write : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (head : ExpandHeaderGrant (expandSaved s))
    (payload : CoordinateSnapshotGrant (expandPayloadEntry s) .x1 0 24)
    (p : Word) (frame : 96 ≤ (p - (s.sp - 96#64)).toNat)
    (beforeHeader : 24 ≤ (p - (s.sp - 160#64)).toNat)
    (beforeCopy : 32 ≤ (p - (s.sp - 160#64 + 24#64)).toNat) :
    (expandSHAEntry windows s).mem.cells p = s.mem.cells p := by
  have after := expandSHAEntry_afterSave windows s aligned slotAligned write head payload p beforeHeader beforeCopy
  have savedMem : (expandSaved s).mem = frameMem s 96#64 := by
    unfold expandSaved expandSave
    rw [enter_caller s _ aligned slotAligned write]
    rfl
  exact after.trans ((congrArg (fun m : Arm64.Memory => m.cells p) savedMem).trans
    (writeWords_outside _ _ _ 12 _ frame))

end Crypto.Ed25519.PublicKey.ARM64
