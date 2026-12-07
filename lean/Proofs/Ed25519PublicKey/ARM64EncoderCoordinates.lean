import Proofs.HMACSHA256.ARM64Memory
import Proofs.Ed25519PublicKey.ARM64EncoderPowerBindingCore
import Proofs.Ed25519PublicKey.ARM64EncoderArithmeticGeometry

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.X25519.Add.ARM64 (readWords storeWords)
open Crypto.Reference.SHA512Block (Word)

private theorem readCoordinateWords_agree (m n : Arm64.Memory) (p : Word)
    (same : ∀ j : Fin 32, m.cells (p + BitVec.ofNat 64 j.val) = n.cells (p + BitVec.ofNat 64 j.val)) :
    readWords m p = readWords n p := by
  have word (off : Nat) (bound : off ≤ 24) :
      m.read64 (p + BitVec.ofNat 64 off) = n.read64 (p + BitVec.ofNat 64 off) := by
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact same ⟨off + j.val, by omega⟩
  have low : m.read64 p = n.read64 p := by simpa using word 0 (by decide)
  have a : m.read64 (p + 8) = n.read64 (p + 8) := word 8 (by decide)
  have b : m.read64 (p + 16) = n.read64 (p + 16) := word 16 (by decide)
  have c : m.read64 (p + 24) = n.read64 (p + 24) := word 24 (by decide)
  unfold readWords
  rw [low, a, b, c]

private theorem fieldsOfMemory {s t : Arm64.State} (address : Word) (same : s.mem = t.mem) :
    fieldAt s address = fieldAt t address := by unfold fieldAt; rw [same]

private theorem fieldSlotGap (slot target : Nat) (limit : slot + 32 ≤ 1024) (size : target ≤ 1024)
    (apart : slot + 32 ≤ target ∨ target + 32 ≤ slot) (j : Fin 32) :
    32 ≤ (BitVec.ofNat 64 (slot + j.val) - BitVec.ofNat 64 target).toNat := by
  rcases apart with below | above
  · exact outputSeparation _ _ (by have := j.isLt; omega) (by omega)
  · have a : (BitVec.ofNat 64 (slot + j.val)).toNat = slot + j.val := Nat.mod_eq_of_lt (by have := j.isLt; omega)
    have b : (BitVec.ofNat 64 target).toNat = target := Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [a, b]; omega)), a, b]
    omega

private theorem mulSlotFrame {s entry : Arm64.State} {src inv : Word} {target : Nat}
    (access : FieldAccess .mul entry) (args : EncodeCallGeometry s entry (s.sp + BitVec.ofNat 64 target) src inv)
    (slot : Nat) (limit : slot + 32 ≤ 1024) (size : target ≤ 1024)
    (apart : slot + 32 ≤ target ∨ target + 32 ≤ slot) :
    fieldAt (runDecoded (fieldOperations .mul) entry) (s.sp + BitVec.ofNat 64 slot) =
      fieldAt s (s.sp + BitVec.ofNat 64 slot) := by
  apply fieldAt_agrees
  intro j
  let p := s.sp + BitVec.ofNat 64 slot + BitVec.ofNat 64 j.val
  have dst : 32 ≤ (p - entry.readReg64 .x0).toNat := by
    unfold p
    rw [args.destination, BitVec.add_assoc, ← BitVec.ofNat_add, shifted_delta]
    exact fieldSlotGap slot target limit size apart j
  have scratch : 64 ≤ (p - Crypto.X25519.Mul.ARM64.scratch entry).toNat := by
    unfold p
    rw [Crypto.X25519.Mul.ARM64.scratch, args.stack, BitVec.add_assoc, ← BitVec.ofNat_add,
      BitVec.sub_eq_add_neg s.sp, shifted_delta, BitVec.toNat_sub]
    have small : (BitVec.ofNat 64 (slot + j.val)).toNat = slot + j.val :=
      Nat.mod_eq_of_lt (by have := j.isLt; omega)
    rw [small]
    change 64 ≤ (64 + (slot + j.val)) % 2^64
    rw [Nat.mod_eq_of_lt (by have := j.isLt; omega)]
    omega
  exact (field_outside .mul entry access p dst (fun _ => scratch)).trans
    (congrArg (fun m : Arm64.Memory => m.cells p) args.memory)

private theorem xMul_keeps {base s} (path : PointEncodePlacement base s)
    (slot : Nat) (limit : slot + 32 ≤ 1024)
    (apart : slot + 32 ≤ 32 ∨ 64 ≤ slot) :
    fieldAt (encX base s) ((encPowered base s).sp + BitVec.ofNat 64 slot) =
      fieldAt (encPowered base s) ((encPowered base s).sp + BitVec.ofNat 64 slot) :=
  mulSlotFrame path.xMul (encXEntry_geometry base s) slot limit (by decide) apart

private theorem yMul_keeps {base s} (path : PointEncodePlacement base s)
    (slot : Nat) (limit : slot + 32 ≤ 1024)
    (apart : slot + 32 ≤ 64 ∨ 96 ≤ slot) :
    fieldAt (encY base s) ((encX base s).sp + BitVec.ofNat 64 slot) =
      fieldAt (encX base s) ((encX base s).sp + BitVec.ofNat 64 slot) :=
  mulSlotFrame path.yMul (encYEntry_geometry base s) slot limit (by decide) apart

structure EncoderFieldBindings (base : Word) (s : Arm64.State) : Prop where
  x : fieldAt (encXEntry base s) ((encXEntry base s).readReg64 .x1) = (encodingPoint s).x
  y : fieldAt (encYEntry base s) ((encYEntry base s).readReg64 .x1) = (encodingPoint s).y
  inverseX : fieldAt (encXEntry base s) ((encXEntry base s).readReg64 .x2) = encodingInverse base s
  inverseY : fieldAt (encYEntry base s) ((encYEntry base s).readReg64 .x2) = encodingInverse base s
  rawX : fieldAt (encFreezeXEntry base s) ((encFreezeXEntry base s).readReg64 .x1) = encodingXProduct base s
  rawY : fieldAt (encFreezeYEntry base s) ((encFreezeYEntry base s).readReg64 .x1) = encodingYProduct base s
  savedX : encodeXLimb (encCanonY base s) = readWords (encCanonX base s).mem ((encFreezeXEntry base s).readReg64 .x0)
  savedY : encodeYLimb (encCanonY base s) = readWords (encCanonY base s).mem ((encFreezeYEntry base s).readReg64 .x0)
  target : (encCanonY base s).readReg64 .x19 = s.readReg64 .x0

attribute [local irreducible] encPowered encXEntry encX encYEntry encY encFreezeXEntry encCanonX encFreezeYEntry encCanonY

private theorem pointAt_x (cpu : Arm64.State) (p : Word) :
    (pointAt cpu p).x = fieldAt cpu p := rfl

private theorem pointAt_y (cpu : Arm64.State) (p : Word) :
    (pointAt cpu p).y = fieldAt cpu (p + 32#64) := rfl

private theorem pointX_equal (left right : Arm64.State) (lp rp : Word)
    (same : pointAt left lp = pointAt right rp) : fieldAt left lp = (pointAt right rp).x :=
  (pointAt_x left lp).symm.trans (congrArg Crypto.Ed25519.PublicKey.PointWords.x same)

private theorem pointY_equal (left right : Arm64.State) (lp rp : Word)
    (same : pointAt left lp = pointAt right rp) : fieldAt left (lp + 32#64) = (pointAt right rp).y :=
  (pointAt_y left lp).symm.trans (congrArg Crypto.Ed25519.PublicKey.PointWords.y same)

private theorem encoder_xValue {base s} (power : EncoderPowerBindings base s) :
    fieldAt (encXEntry base s) ((encXEntry base s).readReg64 .x1) = (encodingPoint s).x := by
  let X := encXEntry_geometry base s
  have source : (encXEntry base s).readReg64 .x1 = s.readReg64 .x1 := X.source.trans power.pointPointer
  have actual : fieldAt (encPowered base s) (s.readReg64 .x1) = (encodingPoint s).x :=
    pointX_equal (encPowered base s) s (s.readReg64 .x1) (s.readReg64 .x1) power.input
  exact (congrArg (fieldAt (encXEntry base s)) source).trans
    ((fieldsOfMemory _ X.memory).trans actual)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem encoder_yValue {base s} (path : PointEncodePlacement base s) (power : EncoderPowerBindings base s) :
    fieldAt (encYEntry base s) ((encYEntry base s).readReg64 .x1) = (encodingPoint s).y := by
  let powered := encPowered base s
  let x := encX base s
  let Y := encYEntry_geometry base s
  have fromX := encX_geometry path
  let p := s.readReg64 .x1 + 32#64
  have actual : fieldAt powered p = (encodingPoint s).y :=
    pointY_equal powered s (s.readReg64 .x1) (s.readReg64 .x1) power.input
  have ySource : (encYEntry base s).readReg64 .x1 = p :=
    Y.source.trans (congrArg (· + 32#64) (fromX.pointPtr.trans power.pointPointer))
  have yPtr : p = powered.sp + BitVec.ofNat 64 288 := by
    unfold p
    rw [power.pointOffset, BitVec.add_assoc]
    rfl
  calc
    fieldAt (encYEntry base s) ((encYEntry base s).readReg64 .x1) = fieldAt (encYEntry base s) p :=
      congrArg (fieldAt (encYEntry base s)) ySource
    _ = fieldAt x p := fieldsOfMemory _ Y.memory
    _ = fieldAt x (powered.sp + BitVec.ofNat 64 288) := congrArg (fieldAt x) yPtr
    _ = fieldAt powered (powered.sp + BitVec.ofNat 64 288) := xMul_keeps path 288 (by decide) (.inr (by decide))
    _ = fieldAt powered p := congrArg (fieldAt powered) yPtr.symm
    _ = (encodingPoint s).y := actual

private theorem encoder_inverseX {base s} (power : EncoderPowerBindings base s) :
    fieldAt (encXEntry base s) ((encXEntry base s).readReg64 .x2) = encodingInverse base s := by
  let X := encXEntry_geometry base s
  let p := (encPowerEntry s).readReg64 .x2
  have source : (encXEntry base s).readReg64 .x2 = p := X.other.trans power.inversePointer.symm
  unfold encodingInverse
  exact (congrArg (fieldAt (encXEntry base s)) source).trans (fieldsOfMemory p X.memory)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem encoder_inverseY {base s} (path : PointEncodePlacement base s) (power : EncoderPowerBindings base s) :
    fieldAt (encYEntry base s) ((encYEntry base s).readReg64 .x2) = encodingInverse base s := by
  let powered := encPowered base s
  let x := encX base s
  let Y := encYEntry_geometry base s
  have source : (encYEntry base s).readReg64 .x2 = powered.sp := Y.other.trans (encX_geometry path).stack
  have kept : fieldAt x powered.sp = fieldAt powered powered.sp := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using xMul_keeps path 0 (by decide) (.inl (by decide))
  unfold encodingInverse
  calc
    fieldAt (encYEntry base s) ((encYEntry base s).readReg64 .x2) = fieldAt (encYEntry base s) powered.sp :=
      congrArg (fieldAt (encYEntry base s)) source
    _ = fieldAt x powered.sp := fieldsOfMemory _ Y.memory
    _ = fieldAt powered powered.sp := kept
    _ = fieldAt powered ((encPowerEntry s).readReg64 .x2) := congrArg (fieldAt powered) power.inversePointer.symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem encoder_freezeInputs {base s} (path : PointEncodePlacement base s) :
    fieldAt (encFreezeXEntry base s) ((encFreezeXEntry base s).readReg64 .x1) = encodingXProduct base s ∧
    fieldAt (encFreezeYEntry base s) ((encFreezeYEntry base s).readReg64 .x1) = encodingYProduct base s := by
  let X := encXEntry_geometry base s
  let Y := encYEntry_geometry base s
  let FX := encFreezeX_geometry base s
  let FY := encFreezeY_geometry base s
  have x := encX_geometry path
  have y := encY_geometry path
  have frozenX := encCanonX_geometry path
  refine ⟨?_, ?_⟩
  · unfold encodingXProduct
    rw [FX.source, y.stack, X.destination, ← x.stack]
    exact (fieldsOfMemory _ FX.memory).trans (yMul_keeps path 32 (by decide) (.inl (by decide)))
  · unfold encodingYProduct
    rw [FY.source, frozenX.stack, Y.destination, ← y.stack]
    have copy : (encCanonX base s).mem = storeWords (encFreezeXEntry base s).mem
        ((encFreezeXEntry base s).readReg64 .x0)
        (Crypto.Ed25519.Freeze.reduceWords (readWords (encFreezeXEntry base s).mem ((encFreezeXEntry base s).readReg64 .x1))) := by
      unfold encCanonX freezeOps
      exact (Crypto.Ed25519.Freeze.ARM64.serial _ path.freezeXAccess).1
    apply (fieldsOfMemory _ FY.memory).trans
    apply fieldAt_agrees
    intro j
    rw [copy, FX.destination]
    have outside : 32 ≤ ((encY base s).sp + 64#64 + BitVec.ofNat 64 j.val - ((encY base s).sp + 32#64)).toNat := by
      rw [BitVec.add_assoc, ← show BitVec.ofNat 64 64 = 64#64 from rfl, ← BitVec.ofNat_add, shifted_delta]
      exact fieldSlotGap 64 32 (by decide) (by decide) (.inr (by decide)) j
    exact (powerStoreWords_outside _ _ _ _ outside).trans
      (congrArg (fun m : Arm64.Memory => m.cells _) FX.memory)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem encoder_canonicalWords {base s} (path : PointEncodePlacement base s) :
    encodeXLimb (encCanonY base s) = readWords (encCanonX base s).mem ((encFreezeXEntry base s).readReg64 .x0) ∧
    encodeYLimb (encCanonY base s) = readWords (encCanonY base s).mem ((encFreezeYEntry base s).readReg64 .x0) := by
  let FX := encFreezeX_geometry base s
  let FY := encFreezeY_geometry base s
  let x := encCanonX base s
  let y := encCanonY base s
  have xFrame := encCanonX_geometry path
  have yFrame := encCanonY_geometry path
  constructor
  · unfold encodeXLimb
    rw [show y.sp = x.sp from yFrame.stack, FX.destination, ← xFrame.stack]
    have written : y.mem = storeWords (encFreezeYEntry base s).mem ((encFreezeYEntry base s).readReg64 .x0)
        (Crypto.Ed25519.Freeze.reduceWords (readWords (encFreezeYEntry base s).mem ((encFreezeYEntry base s).readReg64 .x1))) := by
      unfold y encCanonY freezeOps
      exact (Crypto.Ed25519.Freeze.ARM64.serial _ path.freezeYAccess).1
    apply readCoordinateWords_agree
    intro j
    rw [written, FY.destination]
    have outside : 32 ≤ (x.sp + 32#64 + BitVec.ofNat 64 j.val - (x.sp + 64#64)).toNat := by
      rw [BitVec.add_assoc, ← show BitVec.ofNat 64 32 = 32#64 from rfl, ← BitVec.ofNat_add, shifted_delta]
      exact fieldSlotGap 32 64 (by decide) (by decide) (.inl (by decide)) j
    exact (powerStoreWords_outside _ _ _ _ outside).trans
      (congrArg (fun mem : Arm64.Memory => mem.cells _) FY.memory)
  · unfold encodeYLimb
    rw [show y.sp = x.sp from yFrame.stack, FY.destination]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem encoder_fieldsFromPower {base s} (path : PointEncodePlacement base s)
    (power : EncoderPowerBindings base s) : EncoderFieldBindings base s := by
  have freeze := encoder_freezeInputs path
  have words := encoder_canonicalWords path
  have result : (encCanonY base s).readReg64 .x19 = s.readReg64 .x0 :=
    (encCanonY_geometry path).outputPtr.trans ((encCanonX_geometry path).outputPtr.trans
      ((encY_geometry path).outputPtr.trans ((encX_geometry path).outputPtr.trans power.destination)))
  exact ⟨encoder_xValue power, encoder_yValue path power, encoder_inverseX power, encoder_inverseY path power,
    freeze.1, freeze.2, words.1, words.2, result⟩

end Crypto.Ed25519.PublicKey.ARM64
