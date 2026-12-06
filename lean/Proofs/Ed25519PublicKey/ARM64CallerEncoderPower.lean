import Proofs.Ed25519PublicKey.ARM64CallerPowerABI

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Ed25519.PublicKey (CallerGeometry)
open Crypto.Reference.SHA512Block (Word)

structure EncoderPowerBindings (base : Word) (s : Arm64.State) : Prop where
  power : PowerReturnMath (base + 976#64) (encPowerEntry s)
  z : fieldAt (encPowerEntry s) ((encPowerEntry s).readReg64 .x0) = (encodingPoint s).z
  exponentPointer : (encPowerEntry s).readReg64 .x1 = base + 2072#64
  frame : (encPowered base s).sp = (encPowerEntry s).sp
  localStack : (encPowered base s).sp = s.sp - 192#64
  destination : (encPowered base s).readReg64 .x19 = s.readReg64 .x0
  pointPointer : (encPowered base s).readReg64 .x20 = s.readReg64 .x1
  inversePointer : (encPowerEntry s).readReg64 .x2 = (encPowered base s).sp
  pointOffset : s.readReg64 .x1 = (encPowered base s).sp + 256#64
  input : pointAt (encPowered base s) (s.readReg64 .x1) = encodingPoint s
  above : ∀ off ≤ 672, let p := s.sp + BitVec.ofNat 64 off
    (encPowered base s).mem.cells p = s.mem.cells p

structure EncoderPowerResources (base : Word) (s : Arm64.State) : Prop where
  save : SnapshotFrameGrant s
  powerSave : SnapshotFrameGrant (encPowerEntry s)
  powerSeed : PowerSeedAccess (powerSaved (encPowerEntry s))
  returns : (powerReturned (base + 976#64) (encPowerEntry s)).pc = (encPowerEntry s).readReg64 .lr

attribute [local irreducible] publicKeyEncodeEntry publicKeyMultiplyEntry
  publicKeyMultiplied encPowerEntry encPowered

private theorem powerPreservedPoint (before after : Arm64.State) (intermediate : Arm64.Memory)
    (ptr powerSP : Word) (position : ptr = powerSP + 256#64)
    (saved : ∀ j : Fin 128, intermediate.cells (ptr + BitVec.ofNat 64 j.val) =
      before.mem.cells (ptr + BitVec.ofNat 64 j.val))
    (used : ∀ j : Fin 128, let p := powerSP + BitVec.ofNat 64 (256 + j.val)
      after.mem.cells p = intermediate.cells p) : pointAt after ptr = pointAt before ptr := by
  apply pointAt_of_cells
  intro j
  have atPower : ptr + BitVec.ofNat 64 j.val = powerSP + BitVec.ofNat 64 (256 + j.val) := by
    rw [position, BitVec.add_assoc, ← show BitVec.ofNat 64 256 = 256#64 from rfl, ← BitVec.ofNat_add]
  exact (congrArg after.mem.cells atPower).trans ((used j).trans
    ((congrArg intermediate.cells atPower.symm).trans (saved j)))

private theorem encoderSavedPointCells (s : Arm64.State) (memory : Arm64.Memory)
    (same : memory = Crypto.HMACSHA256.ARM64.frameMem s 96#64)
    (outside : ∀ j : Fin 128, 96 ≤ (s.readReg64 .x1 + BitVec.ofNat 64 j.val - (s.sp - 96#64)).toNat) :
    ∀ j : Fin 128, memory.cells (s.readReg64 .x1 + BitVec.ofNat 64 j.val) =
      s.mem.cells (s.readReg64 .x1 + BitVec.ofNat 64 j.val) := by
  intro j
  rw [same]
  exact Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ 12 _ (outside j)

private theorem afterPowerPointCells {base s} (path : PointEncodePlacement base s)
    (powerFrame : SnapshotFrameGrant (encPowerEntry s)) (tail : PowerReturnMath (base + 976#64) (encPowerEntry s))
    (seed : PowerSeedAccess (powerSaved (encPowerEntry s)))
    (output : (encPowerEntry s).readReg64 .x2 = (encPowerEntry s).sp)
    (after : Arm64.Memory) (memory : after = (powerCopied (base + 976#64) (encPowerEntry s)).mem) :
    ∀ j : Fin 128, let p := (encPowerEntry s).sp + BitVec.ofNat 64 (256 + j.val)
      after.cells p = (encPowerEntry s).mem.cells p := by
  intro j
  rw [memory]
  exact powerCopied_keepsAbove path.power powerFrame tail seed output (256 + j.val)
    (by omega) (by have := j.isLt; omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem power_keepsEncoderPoint {base s} (path : PointEncodePlacement base s)
    (encFrame : SnapshotFrameGrant s) (powFrame : SnapshotFrameGrant (encPowerEntry s))
    (tail : PowerReturnMath (base + 976#64) (encPowerEntry s))
    (abi : Crypto.SHA512Block.ARM64.SeedFrameRestored (encPowerEntry s)
      (powerCopied (base + 976#64) (encPowerEntry s)) (powerReturned (base + 976#64) (encPowerEntry s)))
    (seed : PowerSeedAccess (powerSaved (encPowerEntry s)))
    (position : s.readReg64 .x1 = (encPowerEntry s).sp + 256#64)
    (outside : ∀ j : Fin 128, 96 ≤ (s.readReg64 .x1 + BitVec.ofNat 64 j.val - (s.sp - 96#64)).toNat) :
    pointAt (encPowered base s) (s.readReg64 .x1) = encodingPoint s := by
  let pow := encPowerEntry s
  let powered := encPowered base s
  have args := encPowerEntry_arguments s encFrame
  have saved := encoderSavedPointCells s pow.mem args.2.2.2.2.2 outside
  have returned : powered.mem = (powerCopied (base + 976#64) pow).mem := by
    unfold powered encPowered
    exact abi.memory
  have used := afterPowerPointCells path powFrame tail seed args.1 powered.mem returned
  exact powerPreservedPoint s powered pow.mem (s.readReg64 .x1) pow.sp position saved used

private theorem aboveEncodeFrame (s : Arm64.State) (memory : Arm64.Memory)
    (same : memory = Crypto.HMACSHA256.ARM64.frameMem s 96#64) (off : Nat) (small : off ≤ 672) :
    let p := s.sp + BitVec.ofNat 64 off
    memory.cells p = s.mem.cells p := by
  rw [same]
  apply Crypto.HMACSHA256.ARM64.writeWords_outside
  have address : s.sp + BitVec.ofNat 64 off = s.sp - 96#64 + BitVec.ofNat 64 (96 + off) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  rw [address, Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem power_keepsEncoderAbove {base s} (path : PointEncodePlacement base s)
    (encFrame : SnapshotFrameGrant s) (powFrame : SnapshotFrameGrant (encPowerEntry s))
    (tail : PowerReturnMath (base + 976#64) (encPowerEntry s))
    (abi : Crypto.SHA512Block.ARM64.SeedFrameRestored (encPowerEntry s)
      (powerCopied (base + 976#64) (encPowerEntry s)) (powerReturned (base + 976#64) (encPowerEntry s)))
    (seed : PowerSeedAccess (powerSaved (encPowerEntry s))) :
    ∀ off ≤ 672, let p := s.sp + BitVec.ofNat 64 off
      (encPowered base s).mem.cells p = s.mem.cells p := by
  intro off small
  let p := s.sp + BitVec.ofNat 64 off
  let pow := encPowerEntry s
  let copied := powerCopied (base + 976#64) pow
  let powered := encPowered base s
  have args := encPowerEntry_arguments s encFrame
  have stack : pow.sp = s.sp - 192#64 := encoderPowerEntry_stack s encFrame
  have position : p = pow.sp + BitVec.ofNat 64 (192 + off) := by
    unfold p
    rw [stack, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  have loop := powerCopied_keepsAbove path.power powFrame tail seed args.1 (192 + off) (by omega) (by omega)
  have final : powered.mem = copied.mem := by
    unfold powered encPowered
    exact abi.memory
  exact (congrArg (fun mem : Arm64.Memory => mem.cells p) final).trans
    ((congrArg copied.mem.cells position).trans (loop.trans ((congrArg pow.mem.cells position.symm).trans
      (aboveEncodeFrame s pow.mem args.2.2.2.2.2 off small))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem publicKey_encoderPowerWithResources {windows base s} (path : PublicKeyPlacement windows base s)
    (geometry : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1))
    (aligned : s.spAligned = true) (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (read : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → (s.mem.perm p).r = true)
    (stable : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → s.mem.isLazyFree p = false)
    (write : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p →
      ((s.mem.perm p).w && !(s.mem.perm p).x) = true)
    (multiplyStack : (publicKeyMultiplied windows s).sp = (publicKeyMultiplyEntry windows s).sp) :
    EncoderPowerBindings (base + 3792#64) (publicKeyEncodeEntry windows s) ∧
      EncoderPowerResources (base + 3792#64) (publicKeyEncodeEntry windows s) := by
  let enc := publicKeyEncodeEntry windows s
  let pow := encPowerEntry enc
  have avail : 1504 ≤ s.sp.toNat := by cases windows <;> exact geometry.available
  have grants i := publicKey_savedSlot_grants windows s avail read stable write i
  have rootAlign : s.sp &&& 15#64 = 0#64 := beq_iff_eq.mp aligned
  have mulSP := multiplyStack.trans (mulEntry_stack path aligned frameAligned (fun i => (grants i).2))
  have args := publicKeyEncode_arguments windows s
  have stack : enc.sp = s.sp - 288#64 := args.2.2.1.trans mulSP
  have pointPtr : enc.readReg64 .x1 = s.sp - 224#64 := by
    rw [show enc.readReg64 .x1 = _ from args.2.1, mulSP,
      show 288#64 = 224#64 + 64#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have before : PointStackGrants s.sp s := by
    intro n fits
    have bound := publicKey_stackGrants windows s avail read stable write n 8 fits
    cases windows <;> exact bound
  have serial := publicKey_replays windows base s path
  have encPath := serial.linkedEncodeEntry
  have frame := (snapshotFrame_fromStack 288 avail rootAlign (by decide) (by decide) stack
    (before.transport encPath)).1
  have powerSP : pow.sp = s.sp - 480#64 := by
    rw [show pow.sp = _ from encoderPowerEntry_stack enc frame, stack, BitVec.sub_sub]
    rfl
  have powerMemory := before.transport (encPath.trans serial.encode.linkedPowerEntry)
  have powerFrame := (snapshotFrame_fromStack 480 avail rootAlign (by decide) (by decide) powerSP powerMemory).1
  have powArgs := encPowerEntry_arguments enc frame
  have input : pow.readReg64 .x0 = s.sp - 160#64 := by
    rw [show pow.readReg64 .x0 = _ from powArgs.2.1, pointPtr,
      show 224#64 = 160#64 + 64#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have out : pow.readReg64 .x2 = s.sp - 480#64 := powArgs.1.trans powerSP
  have power := powerReturnMath_fromCallerStack path.encode.power powerFrame avail rootAlign powerSP input out powerMemory
  have abi := powerABI_fromCallerStack path.encode.power powerFrame power avail rootAlign powerSP input out powerMemory
  let powered := encPowered (base + 3792#64) enc
  have destination : powered.readReg64 .x19 = enc.readReg64 .x0 := by
    unfold powered encPowered
    exact (abi.registers ⟨2, by decide⟩).trans powArgs.2.2.2.1
  have pointer : powered.readReg64 .x20 = enc.readReg64 .x1 := by
    unfold powered encPowered
    exact (abi.registers ⟨3, by decide⟩).trans powArgs.2.2.2.2.1
  have powerStack : powered.sp = pow.sp := by
    unfold powered encPowered
    exact abi.stack
  have pos : enc.readReg64 .x1 = pow.sp + 256#64 := by
    rw [pointPtr, powerSP, show 480#64 = 224#64 + 256#64 from rfl,
      ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have seed := (powerSeed_fromCallerStack powerFrame avail rootAlign powerSP input powerMemory).1
  refine ⟨⟨power, ?_, ?_, powerStack, powerStack.trans (encoderPowerEntry_stack enc frame),
    destination, pointer, powArgs.1.trans powerStack.symm,
    pos.trans (congrArg (· + 256#64) powerStack.symm), ?_,
    power_keepsEncoderAbove path.encode frame powerFrame power abi seed⟩, ⟨frame, powerFrame, seed, abi.returns⟩⟩
  · apply encPowerEntry_z enc frame
    intro j
    have src : enc.readReg64 .x1 + 64#64 = s.sp - 160#64 := powArgs.2.1.symm.trans input
    rw [src, stack, BitVec.sub_sub, show 288#64 + 96#64 = 384#64 from rfl,
      inStack s.sp 160 1344 (by decide), inStack s.sp 384 1120 (by decide),
      BitVec.add_assoc, ← BitVec.ofNat_add, shifted_delta, BitVec.toNat_sub]
    have small : (BitVec.ofNat 64 (1344 + j.val)).toNat = 1344 + j.val :=
      Nat.mod_eq_of_lt (by have := j.isLt; omega)
    rw [small]
    change 96 ≤ (2^64 - 1120 + (1344 + j.val)) % 2^64
    rw [show 2^64 - 1120 + (1344 + j.val) = 2^64 + (224 + j.val) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by have := j.isLt; omega)]
    omega
  · rw [show pow.readReg64 .x1 = _ from powArgs.2.2.1, show enc.pc = _ from path.encode.pc]
  · have before (j : Fin 128) : 96 ≤
        (enc.readReg64 .x1 + BitVec.ofNat 64 j.val - (enc.sp - 96#64)).toNat := by
      rw [pointPtr, stack, BitVec.sub_sub, show 288#64 + 96#64 = 384#64 from rfl,
        inStack s.sp 224 1280 (by decide), inStack s.sp 384 1120 (by decide), BitVec.add_assoc,
        ← BitVec.ofNat_add, shifted_delta, BitVec.toNat_sub]
      have small : (BitVec.ofNat 64 (1280 + j.val)).toNat = 1280 + j.val :=
        Nat.mod_eq_of_lt (by have := j.isLt; omega)
      rw [small]
      change 96 ≤ (2^64 - 1120 + (1280 + j.val)) % 2^64
      rw [show 2^64 - 1120 + (1280 + j.val) = 2^64 + (160 + j.val) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by have := j.isLt; omega)]
      omega
    exact power_keepsEncoderPoint path.encode frame powerFrame power abi seed pos before

set_option maxRecDepth 8192 in
theorem publicKey_encoderPower {windows base s} (path : PublicKeyPlacement windows base s)
    (geometry : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1))
    (aligned : s.spAligned = true) (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (read : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → (s.mem.perm p).r = true)
    (stable : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → s.mem.isLazyFree p = false)
    (write : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p →
      ((s.mem.perm p).w && !(s.mem.perm p).x) = true)
    (multiplyStack : (publicKeyMultiplied windows s).sp = (publicKeyMultiplyEntry windows s).sp) :
    EncoderPowerBindings (base + 3792#64) (publicKeyEncodeEntry windows s) :=
  (publicKey_encoderPowerWithResources path geometry aligned frameAligned read stable write multiplyStack).1

end Crypto.Ed25519.PublicKey.ARM64
