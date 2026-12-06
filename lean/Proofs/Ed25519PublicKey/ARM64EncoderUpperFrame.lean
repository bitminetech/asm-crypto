import Proofs.Ed25519PublicKey.ARM64EncoderRestoreGrants
import Proofs.Ed25519PublicKey.ARM64EncoderCoordinates

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded address_delta)
open Crypto.X25519.Add.ARM64 (readWords storeWords)
open Crypto.Reference.SHA512Block (Word)

private theorem slotBelowByte (sp : Word) (slot off : Nat) (limit : off ≤ 864) (gap : slot + 32 ≤ off) :
    32 ≤ (sp + BitVec.ofNat 64 off - (sp + BitVec.ofNat 64 slot)).toNat := by
  rw [shifted_delta]
  have a : (BitVec.ofNat 64 slot).toNat = slot := Nat.mod_eq_of_lt (by omega)
  have b : (BitVec.ofNat 64 off).toNat = off := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [a,b]; omega)), a, b]
  omega

private theorem EncodeCallGeometry.mulKeepsByte {s entry : Arm64.State} {a b : Word} {dst : Nat}
    (args : EncodeCallGeometry s entry (s.sp + BitVec.ofNat 64 dst) a b) (access : FieldAccess .mul entry)
    (out : Arm64.State) (shape : out = runDecoded (fieldOperations .mul) entry)
    (off : Nat) (upper : off ≤ 864) (apart : dst + 32 ≤ off) :
    let p := s.sp + BitVec.ofNat 64 off
    out.mem.cells p = s.mem.cells p := by
  let p := s.sp + BitVec.ofNat 64 off
  have dstOutside : 32 ≤ (p - entry.readReg64 .x0).toNat := by
    rw [args.destination]
    exact slotBelowByte s.sp dst off upper apart
  have outside : 64 ≤ (p - Crypto.X25519.Mul.ARM64.scratch entry).toNat := by
    unfold p
    rw [Crypto.X25519.Mul.ARM64.scratch, args.stack, BitVec.sub_eq_add_neg s.sp, shifted_delta, BitVec.toNat_sub]
    have finite : (BitVec.ofNat 64 off).toNat = off := Nat.mod_eq_of_lt (by omega)
    rw [finite]
    change 64 ≤ (64 + off) % 2^64
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [shape]
  exact (field_outside .mul entry access p dstOutside (fun _ => outside)).trans
    (congrArg (fun m : Arm64.Memory => m.cells p) args.memory)

private theorem EncodeCallGeometry.freezeKeepsByte {s entry : Arm64.State} {a b : Word} {dst : Nat}
    (args : EncodeCallGeometry s entry (s.sp + BitVec.ofNat 64 dst) a b)
    (access : Crypto.Ed25519.Freeze.ARM64.Operands entry)
    (out : Arm64.State) (shape : out = runDecoded freezeOps entry)
    (off : Nat) (upper : off ≤ 864) (apart : dst + 32 ≤ off) :
    let p := s.sp + BitVec.ofNat 64 off
    out.mem.cells p = s.mem.cells p := by
  let p := s.sp + BitVec.ofNat 64 off
  have dstOutside : 32 ≤ (p - entry.readReg64 .x0).toNat := by
    rw [args.destination]
    exact slotBelowByte s.sp dst off upper apart
  let words := Crypto.Ed25519.Freeze.reduceWords (readWords entry.mem (entry.readReg64 .x1))
  have changed : (runDecoded freezeOps entry).mem = storeWords entry.mem (entry.readReg64 .x0) words := by
    unfold freezeOps
    exact (Crypto.Ed25519.Freeze.ARM64.serial entry access).1
  have kept := powerStoreWords_outside entry.mem (entry.readReg64 .x0) p words dstOutside
  rw [shape]
  exact (congrArg (fun m : Arm64.Memory => m.cells p) changed).trans
    (kept.trans (congrArg (fun m : Arm64.Memory => m.cells p) args.memory))

attribute [local irreducible] encPowered encX encY encCanonX encCanonY encodeStored encodeReturned

private theorem moveCellFrame (before after : Arm64.Memory) (old new : Word) (off : Nat)
    (stack : old = new)
    (kept : after.cells (old + BitVec.ofNat 64 off) = before.cells (old + BitVec.ofNat 64 off)) :
    after.cells (new + BitVec.ofNat 64 off) = before.cells (new + BitVec.ofNat 64 off) := by
  rw [stack] at kept
  exact kept

private theorem encX_shape (base : Word) (s : Arm64.State) :
    encX base s = runDecoded (fieldOperations .mul) (encXEntry base s) := by unfold encX; rfl

private theorem encY_shape (base : Word) (s : Arm64.State) :
    encY base s = runDecoded (fieldOperations .mul) (encYEntry base s) := by unfold encY; rfl

private theorem encCanonX_shape (base : Word) (s : Arm64.State) :
    encCanonX base s = runDecoded freezeOps (encFreezeXEntry base s) := by unfold encCanonX; rfl

private theorem encCanonY_shape (base : Word) (s : Arm64.State) :
    encCanonY base s = runDecoded freezeOps (encFreezeYEntry base s) := by unfold encCanonY; rfl

private theorem encoderXKeepsFrame {base s} (path : PointEncodePlacement base s)
    (off : Nat) (lower : 96 ≤ off) (upper : off ≤ 864) :
    let p := (encPowered base s).sp + BitVec.ofNat 64 off
    (encX base s).mem.cells p = (encPowered base s).mem.cells p := by
  exact (encXEntry_geometry base s).mulKeepsByte path.xMul (encX base s) (encX_shape base s) off upper
    (by omega : 32 + 32 ≤ off)

private theorem encoderYKeepsFrame {base s} (path : PointEncodePlacement base s)
    (off : Nat) (lower : 96 ≤ off) (upper : off ≤ 864) :
    let p := (encX base s).sp + BitVec.ofNat 64 off
    (encY base s).mem.cells p = (encX base s).mem.cells p := by
  exact (encYEntry_geometry base s).mulKeepsByte path.yMul (encY base s) (encY_shape base s) off upper
    (by omega : 64 + 32 ≤ off)

private theorem encoderFreezeXKeepsFrame {base s} (path : PointEncodePlacement base s)
    (off : Nat) (lower : 96 ≤ off) (upper : off ≤ 864) :
    let p := (encY base s).sp + BitVec.ofNat 64 off
    (encCanonX base s).mem.cells p = (encY base s).mem.cells p := by
  exact (encFreezeX_geometry base s).freezeKeepsByte path.freezeXAccess (encCanonX base s) (encCanonX_shape base s) off upper
    (by omega : 32 + 32 ≤ off)

private theorem encoderFreezeYKeepsFrame {base s} (path : PointEncodePlacement base s)
    (off : Nat) (lower : 96 ≤ off) (upper : off ≤ 864) :
    let p := (encCanonX base s).sp + BitVec.ofNat 64 off
    (encCanonY base s).mem.cells p = (encCanonX base s).mem.cells p := by
  exact (encFreezeY_geometry base s).freezeKeepsByte path.freezeYAccess (encCanonY base s) (encCanonY_shape base s) off upper
    (by omega : 64 + 32 ≤ off)

private theorem stableThroughEncoder (A X Y U V : Arm64.Memory) (p : Word)
    (x : X.cells p = A.cells p) (y : Y.cells p = X.cells p) (u : U.cells p = Y.cells p)
    (v : V.cells p = U.cells p) : V.cells p = A.cells p :=
  v.trans (u.trans (y.trans x))

set_option maxRecDepth 8192 in
private theorem yKeepsPowerFrame {base s} (path : PointEncodePlacement base s)
    (off : Nat) (lower : 96 ≤ off) (upper : off ≤ 864) :
    let p := (encPowered base s).sp + BitVec.ofNat 64 off
    (encY base s).mem.cells p = (encX base s).mem.cells p :=
  moveCellFrame (encX base s).mem (encY base s).mem (encX base s).sp (encPowered base s).sp off
    (encX_geometry path).stack (encoderYKeepsFrame path off lower upper)

set_option maxRecDepth 8192 in
private theorem freezeXKeepsPowerFrame {base s} (path : PointEncodePlacement base s)
    (off : Nat) (lower : 96 ≤ off) (upper : off ≤ 864) :
    let p := (encPowered base s).sp + BitVec.ofNat 64 off
    (encCanonX base s).mem.cells p = (encY base s).mem.cells p :=
  moveCellFrame (encY base s).mem (encCanonX base s).mem (encY base s).sp (encPowered base s).sp off
    ((encY_geometry path).stack.trans (encX_geometry path).stack) (encoderFreezeXKeepsFrame path off lower upper)

set_option maxRecDepth 8192 in
private theorem freezeYKeepsPowerFrame {base s} (path : PointEncodePlacement base s)
    (off : Nat) (lower : 96 ≤ off) (upper : off ≤ 864) :
    let p := (encPowered base s).sp + BitVec.ofNat 64 off
    (encCanonY base s).mem.cells p = (encCanonX base s).mem.cells p :=
  moveCellFrame (encCanonX base s).mem (encCanonY base s).mem (encCanonX base s).sp (encPowered base s).sp off
    ((encCanonX_geometry path).stack.trans ((encY_geometry path).stack.trans (encX_geometry path).stack))
    (encoderFreezeYKeepsFrame path off lower upper)

set_option maxRecDepth 8192 in
theorem encoderArithmetic_keeps {base s} (path : PointEncodePlacement base s)
    (off : Nat) (lower : 96 ≤ off) (upper : off ≤ 864) :
    let p := (encPowered base s).sp + BitVec.ofNat 64 off
    (encCanonY base s).mem.cells p = (encPowered base s).mem.cells p :=
  stableThroughEncoder (encPowered base s).mem (encX base s).mem (encY base s).mem
    (encCanonX base s).mem (encCanonY base s).mem ((encPowered base s).sp + BitVec.ofNat 64 off)
    (encoderXKeepsFrame path off lower upper) (yKeepsPowerFrame path off lower upper)
    (freezeXKeepsPowerFrame path off lower upper) (freezeYKeepsPowerFrame path off lower upper)

private theorem encoderReturn_memory (s : Arm64.State) (grant : EncoderRestoreAccess s) :
    (runDecoded encodeRestore s).mem = s.mem := by
  unfold encodeRestore
  rw [Crypto.Poly1305.ARM64.leave_caller _ 96#12 grant.aligned grant.read]
  rfl

private theorem encoderFinish_keeps {base s} (path : PointEncodePlacement base s)
    (fields : EncoderFieldBindings base s) (restore : EncoderRestoreAccess (encodeStored base s))
    (p : Word) (apart : 32 ≤ (p - s.readReg64 .x0).toNat) :
    (encodeReturned base s).mem.cells p = (encCanonY base s).mem.cells p := by
  let canon := encCanonY base s
  have memory : (encodeStored base s).mem = storeWords canon.mem (canon.readReg64 .x19)
      (Crypto.Ed25519.PublicKey.setSignBit (encodeXLimb canon) (encodeYLimb canon)) := by
    unfold encodeStored
    exact (encodeFinish_effect _ path.finish).memory
  have written : (encodeStored base s).mem.cells p = canon.mem.cells p := by
    have allowed : 32 ≤ (p - canon.readReg64 .x19).toNat := by rw [show canon.readReg64 .x19 = _ from fields.target]; exact apart
    exact (congrArg (fun mem : Arm64.Memory => mem.cells p) memory).trans (powerStoreWords_outside _ _ _ _ allowed)
  have returned : (encodeReturned base s).mem = (encodeStored base s).mem := by
    unfold encodeReturned
    exact encoderReturn_memory _ restore
  exact (congrArg (fun mem : Arm64.Memory => mem.cells p) returned).trans written

private theorem callerOffsetTranslate (root active : Word) (position : active = root - 192#64) (off : Nat) :
    active + BitVec.ofNat 64 (192 + off) = root + BitVec.ofNat 64 off := by
  rw [position, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]

private theorem memoryFactAt (a b : Arm64.Memory) (before after : Word) (same : before = after)
    (fact : a.cells before = b.cells before) : a.cells after = b.cells after := by
  rw [same] at fact
  exact fact

set_option maxRecDepth 8192 in
private theorem encoderCalculation_keepsAt {base s} (path : PointEncodePlacement base s)
    (position : (encPowered base s).sp = s.sp - 192#64) (off : Nat) (upper : off ≤ 672) :
    let p := s.sp + BitVec.ofNat 64 off
    (encCanonY base s).mem.cells p = (encPowered base s).mem.cells p :=
  memoryFactAt (encCanonY base s).mem (encPowered base s).mem
    ((encPowered base s).sp + BitVec.ofNat 64 (192 + off)) (s.sp + BitVec.ofNat 64 off)
    (callerOffsetTranslate s.sp (encPowered base s).sp position off)
    (encoderArithmetic_keeps path (192 + off) (by omega) (by omega))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem encoder_keepsAbove {base s} (path : PointEncodePlacement base s) (power : EncoderPowerBindings base s)
    (fields : EncoderFieldBindings base s) (restore : EncoderRestoreAccess (encodeStored base s))
    (off : Nat) (upper : off ≤ 672) (apart : 32 ≤ (s.sp + BitVec.ofNat 64 off - s.readReg64 .x0).toNat) :
    let p := s.sp + BitVec.ofNat 64 off
    (encodeReturned base s).mem.cells p = s.mem.cells p := by
  let p := s.sp + BitVec.ofNat 64 off
  have before := power.above off upper
  have calcMem := encoderCalculation_keepsAt path power.localStack off upper
  exact (encoderFinish_keeps path fields restore p apart).trans (calcMem.trans before)

set_option maxRecDepth 8192 in
theorem encoder_keepsAtAddress {base s} (path : PointEncodePlacement base s)
    (power : EncoderPowerBindings base s) (fields : EncoderFieldBindings base s)
    (restore : EncoderRestoreAccess (encodeStored base s))
    (p : Word) (off : Nat) (upper : off ≤ 672) (position : s.sp + BitVec.ofNat 64 off = p)
    (apart : 32 ≤ (p - s.readReg64 .x0).toNat) :
    (encodeReturned base s).mem.cells p = s.mem.cells p := by
  apply memoryFactAt (encodeReturned base s).mem s.mem _ p position
  exact encoder_keepsAbove path power fields restore off upper (by rw [position]; exact apart)

end Crypto.Ed25519.PublicKey.ARM64
