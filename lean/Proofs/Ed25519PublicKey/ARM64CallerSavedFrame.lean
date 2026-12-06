import Proofs.Ed25519PublicKey.ARM64EncoderUpperFrame

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded address_reconstruct caller_region_contains_offset)
open Crypto.Ed25519.PublicKey (CallerGeometry outputRegion)
open Crypto.SHA512Block.ARM64 (SeedFrameRestored)
open Crypto.Reference.SHA512Block (Word)

private theorem savedFrame_offset (sp : Word) (i : Fin 12) (j : Fin 8) :
    sp - 96#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val =
      sp - 288#64 + BitVec.ofNat 64 (192 + 8 * i.val + j.val) := by
  rw [BitVec.ofNat_add, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc,
    show 288#64 = 96#64 + 192#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]

private theorem savedFrame_outsideResult {windows : Bool} {base : Word} {s : Arm64.State}
    (geometry : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1))
    (i : Fin 12) (j : Fin 8) :
    let p := s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
    32 ≤ (p - s.readReg64 .x1).toNat := by
  let p := s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
  have available : 1504 ≤ s.sp.toNat := by cases windows <;> exact geometry.available
  have within := publicKey_savedByte_in_stack windows s.sp available i j
  change 32 ≤ (p - s.readReg64 .x1).toNat
  by_contra! near
  let dst := s.readReg64 .x1
  have included : (outputRegion dst).Contains p := by
    have pos := address_reconstruct dst p
    rw [← pos]
    exact caller_region_contains_offset _ geometry.outputValid _ near
  exact geometry.stackOutput p ⟨within, included⟩

attribute [local irreducible] publicKeyMultiplyEntry publicKeyMultiplied publicKeyEncodeEntry
  publicKeyExpanded publicKeyEncoded publicKeyReadyReturn

set_option maxRecDepth 8192 in
private theorem savedCells_afterMultiply {windows base s} (path : PublicKeyPlacement windows base s)
    (stack : (publicKeyMultiplyEntry windows s).sp = s.sp - 288#64)
    (frame : SnapshotFrameGrant (publicKeyMultiplyEntry windows s))
    (copy : SnapshotSequenceGrant (mulPointers (publicKeyMultiplyEntry windows s)) .x2 256)
    (neutral : MulNeutralGrant (publicKeyMultiplyEntry windows s))
    (resources : ∀ n < 256, MulRoundResources (mulPrefix (publicKeyMultiplyEntry windows s) n))
    (tail : MulReturnMath (publicKeyMultiplyEntry windows s))
    (abi : SeedFrameRestored (publicKeyMultiplyEntry windows s) (mulOutput (publicKeyMultiplyEntry windows s))
      (publicKeyMultiplied windows s))
    (i : Fin 12) (j : Fin 8) :
    let p := s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
    (publicKeyMultiplied windows s).mem.cells p = (publicKeyExpanded windows s).mem.cells p := by
  let entry := publicKeyMultiplyEntry windows s
  let p := s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
  have arg := publicKeyMultiply_arguments windows s
  have destination : entry.readReg64 .x0 = entry.sp + 64#64 :=
    arg.1.trans (congrArg (· + 64#64) arg.2.2.2.2.1.symm)
  have slot : p = entry.sp + BitVec.ofNat 64 (192 + 8 * i.val + j.val) := by
    rw [show entry.sp = _ from stack]
    exact savedFrame_offset s.sp i j
  have native : SeedFrameRestored entry (mulOutput entry) (mulReturned entry) := by
    unfold publicKeyMultiplied at abi
    exact abi
  have stored := pointMultiply_keepsAbove path.mul frame copy neutral resources tail native destination
    (192 + 8 * i.val + j.val) (by omega) (by have := i.isLt; have := j.isLt; omega)
  have data : (publicKeyMultiplied windows s).mem.cells p = entry.mem.cells p := by
    unfold publicKeyMultiplied
    exact (congrArg (mulReturned entry).mem.cells slot).trans (stored.trans (congrArg entry.mem.cells slot.symm))
  exact data.trans (congrArg (fun mem : Arm64.Memory => mem.cells p) arg.2.2.2.2.2)

private theorem statusMemory (s : Arm64.State) : (runDecoded publicKeyStatusCode s).mem = s.mem := rfl

private theorem publicKeyReadyMemory (windows : Bool) (base : Word) (s : Arm64.State) :
    (publicKeyReadyReturn windows base s).mem =
      (encodeReturned (base + 3792#64) (publicKeyEncodeEntry windows s)).mem := by
  unfold publicKeyReadyReturn publicKeyEncoded
  exact statusMemory _

private theorem encoderFrameMemory (ready returned entered previous : Arm64.Memory) (p : Word)
    (readyEq : ready = returned) (kept : returned.cells p = entered.cells p)
    (entryEq : entered = previous) : ready.cells p = previous.cells p := by
  rw [readyEq, ← entryEq]
  exact kept

set_option maxRecDepth 8192 in
private theorem savedCells_afterEncoderAt {windows base s} (path : PublicKeyPlacement windows base s)
    (power : EncoderPowerBindings (base + 3792#64) (publicKeyEncodeEntry windows s))
    (fields : EncoderFieldBindings (base + 3792#64) (publicKeyEncodeEntry windows s))
    (restore : EncoderRestoreAccess (encodeStored (base + 3792#64) (publicKeyEncodeEntry windows s)))
    (p : Word) (off : Nat) (fits : off ≤ 672)
    (slot : (publicKeyEncodeEntry windows s).sp + BitVec.ofNat 64 off = p)
    (apart : 32 ≤ (p - (publicKeyEncodeEntry windows s).readReg64 .x0).toNat) :
    (publicKeyReadyReturn windows base s).mem.cells p = (publicKeyMultiplied windows s).mem.cells p := by
  let enc := publicKeyEncodeEntry windows s
  let ep := base + 3792#64
  have encoded : (encodeReturned ep enc).mem.cells p = enc.mem.cells p :=
    encoder_keepsAtAddress (base := ep) (s := enc) path.encode power fields restore p off fits slot apart
  have args := (publicKeyEncode_arguments windows s).2.2.2
  exact encoderFrameMemory (publicKeyReadyReturn windows base s).mem (encodeReturned ep enc).mem enc.mem
    (publicKeyMultiplied windows s).mem p (publicKeyReadyMemory windows base s) encoded args

set_option maxRecDepth 8192 in
private theorem savedCells_afterEncoder {windows base s} (path : PublicKeyPlacement windows base s)
    (geometry : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1))
    (stack : (publicKeyEncodeEntry windows s).sp = s.sp - 288#64)
    (destination : (publicKeyEncodeEntry windows s).readReg64 .x0 = s.readReg64 .x1)
    (power : EncoderPowerBindings (base + 3792#64) (publicKeyEncodeEntry windows s))
    (fields : EncoderFieldBindings (base + 3792#64) (publicKeyEncodeEntry windows s))
    (restore : EncoderRestoreAccess (encodeStored (base + 3792#64) (publicKeyEncodeEntry windows s)))
    (i : Fin 12) (j : Fin 8) :
    let p := s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
    (publicKeyReadyReturn windows base s).mem.cells p = (publicKeyMultiplied windows s).mem.cells p := by
  let enc := publicKeyEncodeEntry windows s
  let ep := base + 3792#64
  let p := s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
  have slot : p = enc.sp + BitVec.ofNat 64 (192 + 8 * i.val + j.val) :=
    (savedFrame_offset s.sp i j).trans (congrArg (· + BitVec.ofNat 64 (192 + 8 * i.val + j.val)) stack.symm)
  have addressEq : (p - enc.readReg64 .x0).toNat = (p - s.readReg64 .x1).toNat :=
    congrArg (fun x : Word => (p - x).toNat) destination
  have apart : 32 ≤ (p - enc.readReg64 .x0).toNat :=
    (savedFrame_outsideResult geometry i j).trans (Nat.le_of_eq addressEq.symm)
  exact savedCells_afterEncoderAt path power fields restore p (192 + 8 * i.val + j.val)
    (by have := i.isLt; have := j.isLt; omega) slot.symm apart

set_option maxRecDepth 8192 in
theorem publicKey_keepsSaveAfterExpand {windows base s} (path : PublicKeyPlacement windows base s)
    (geometry : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1))
    (stack : (publicKeyMultiplyEntry windows s).sp = s.sp - 288#64)
    (frame : SnapshotFrameGrant (publicKeyMultiplyEntry windows s))
    (copy : SnapshotSequenceGrant (mulPointers (publicKeyMultiplyEntry windows s)) .x2 256)
    (neutral : MulNeutralGrant (publicKeyMultiplyEntry windows s))
    (resources : ∀ n < 256, MulRoundResources (mulPrefix (publicKeyMultiplyEntry windows s) n))
    (tail : MulReturnMath (publicKeyMultiplyEntry windows s))
    (abi : SeedFrameRestored (publicKeyMultiplyEntry windows s) (mulOutput (publicKeyMultiplyEntry windows s))
      (publicKeyMultiplied windows s))
    (destination : (publicKeyEncodeEntry windows s).readReg64 .x0 = s.readReg64 .x1)
    (power : EncoderPowerBindings (base + 3792#64) (publicKeyEncodeEntry windows s))
    (fields : EncoderFieldBindings (base + 3792#64) (publicKeyEncodeEntry windows s))
    (restore : EncoderRestoreAccess (encodeStored (base + 3792#64) (publicKeyEncodeEntry windows s)))
    (i : Fin 12) (j : Fin 8) :
    let p := s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
    (publicKeyReadyReturn windows base s).mem.cells p = (publicKeyExpanded windows s).mem.cells p := by
  have encStack := (publicKeyEncode_arguments windows s).2.2.1.trans (abi.stack.trans stack)
  exact (savedCells_afterEncoder path geometry encStack destination power fields restore i j).trans
    (savedCells_afterMultiply path stack frame copy neutral resources tail abi i j)

end Crypto.Ed25519.PublicKey.ARM64
