import Proofs.Ed25519PublicKey.ARM64SnapshotRead
import Proofs.Ed25519PublicKey.ARM64CallerPowerABI
import Proofs.Ed25519PublicKey.ARM64EncodeReference
import Proofs.Ed25519PublicKey.ARM64EncoderPowerInputs

namespace Crypto.Ed25519.PublicKey.ARM64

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

attribute [local irreducible] encPowerEntry encPowered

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
theorem power_keepsEncoderPoint {base s} (path : PointEncodePlacement base s)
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
theorem power_keepsEncoderAbove {base s} (path : PointEncodePlacement base s)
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

end Crypto.Ed25519.PublicKey.ARM64
