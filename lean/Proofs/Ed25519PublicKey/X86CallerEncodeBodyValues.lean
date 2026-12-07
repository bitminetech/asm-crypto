import Proofs.Ed25519PublicKey.X86CallerEncodeBody

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.X25519.Add (Words)
open Crypto.X25519.Add.X86_64 (memoryWords)
open Crypto.X86_64 (byteView_read64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

set_option allowUnsafeReducibility true in
attribute [local reducible] encPowerEntry encXEntry encYEntry encFreezeXEntry encFreezeYEntry
  encodePowered encodeX encodeY encodeFrozenX encodeFrozenY

structure CallerEncoderBodyValues (base : Val) (s : Cpu) : Prop where
  z : fieldAt (encPowerEntry s) ((encPowerEntry s).regs.get .rdi) = (encodingPoint s).z
  x : fieldAt (encXEntry base s) ((encXEntry base s).regs.get .rsi) = (encodingPoint s).x
  y : fieldAt (encYEntry base s) ((encYEntry base s).regs.get .rsi) = (encodingPoint s).y
  inverseX : fieldAt (encXEntry base s) ((encXEntry base s).regs.get .rdx) = encodingInverse base s
  inverseY : fieldAt (encYEntry base s) ((encYEntry base s).regs.get .rdx) = encodingInverse base s
  rawX : fieldAt (encFreezeXEntry base s) ((encFreezeXEntry base s).regs.get .rsi) = encodingXProduct base s
  rawY : fieldAt (encFreezeYEntry base s) ((encFreezeYEntry base s).regs.get .rsi) = encodingYProduct base s
  savedX : encodeXLimb (encodeFrozenY base s) = memoryWords (encodeFrozenX base s) ((encFreezeXEntry base s).regs.get .rdi)
  savedY : encodeYLimb (encodeFrozenY base s) = memoryWords (encodeFrozenY base s) ((encFreezeYEntry base s).regs.get .rdi)

private theorem floorEq {s t : Cpu} (sp : s.regs.get .rsp = t.regs.get .rsp) :
    encodeLocalFloor s = encodeLocalFloor t := congrArg (· - 208#64) sp

private theorem localFieldPosition (s : Cpu) (off : Nat) :
    s.regs.get .rsp + BitVec.ofNat 64 off = encodeLocalFloor s + BitVec.ofNat 64 (208 + off) := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, encodeLocalFloor, show BitVec.ofNat 64 208 = 208#64 from rfl,
    BitVec.sub_add_cancel]

private theorem branchField {windows root auth c s}
    (b : EncoderLeafResult windows root auth c s) (live : s.ms = none) (o : Nat) (fit : 208 ≤ o) (limit : o + 32 ≤ 560) :
    fieldAt (encodeCallEntry c s) (encodeLocalFloor s + BitVec.ofNat 64 o) =
      fieldAt s (encodeLocalFloor s + BitVec.ofNat 64 o) := by
  exact encoderAtField_kept o (fun j => encoderBranch_keepsByte b.branch live (o + j.val) (by omega)
    (by have := j.isLt; omega))

private theorem affineField {windows root auth c s}
    (b : EncoderAffineRun windows root auth c s) (live : s.ms = none) (o : Nat)
    (fit : 208 ≤ o) (limit : o + 32 ≤ 560)
    (separate : o + 32 ≤ encoderDestinationOffset c ∨ encoderDestinationOffset c + 32 ≤ o) :
    fieldAt (encodeAfter c (imageBase windows root .pointEncode) s) (encodeLocalFloor s + BitVec.ofNat 64 o) =
      fieldAt s (encodeLocalFloor s + BitVec.ofNat 64 o) := by
  apply encoderAtField_kept o
  intro j
  have jFit := j.isLt
  apply encoderAffine_keepsByte b live _ (by omega) (by omega)
  rcases separate with low | high
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private theorem powerField {windows root auth s}
    (b : EncoderPowerRun windows root auth s) (live : s.ms = none) (o : Nat) (fit : 240 ≤ o) (limit : o + 32 ≤ 560) :
    fieldAt (encodeAfter .power (imageBase windows root .pointEncode) s) (encodeLocalFloor s + BitVec.ofNat 64 o) =
      fieldAt s (encodeLocalFloor s + BitVec.ofNat 64 o) :=
  encoderAtField_kept o (fun j => encoderPower_keepsByte b live _ (by omega) (by have := j.isLt; omega))

private theorem callerWords_kept {s t : Cpu} {p : Val}
    (same : ∀ j : Fin 32, t.mem.read (p + BitVec.ofNat 64 j.val) = s.mem.read (p + BitVec.ofNat 64 j.val)) :
    memoryWords t p = memoryWords s p := by
  have word (off : Nat) (fit : off + 8 ≤ 32) :
      t.mem.readSize .q (p + BitVec.ofNat 64 off) = s.mem.readSize .q (p + BitVec.ofNat 64 off) := by
    rw [byteView_read64, byteView_read64]
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact congrArg (fun b : BitVec 8 => some (none, b)) (same ⟨off + j.val, by have := j.isLt; omega⟩)
  have zero : t.mem.readSize .q p = s.mem.readSize .q p := by simpa only [BitVec.add_zero] using word 0 (by decide)
  have a : t.mem.readSize .q (p + 8#64) = s.mem.readSize .q (p + 8#64) := word 8 (by decide)
  have b : t.mem.readSize .q (p + 16#64) = s.mem.readSize .q (p + 16#64) := word 16 (by decide)
  have c : t.mem.readSize .q (p + 24#64) = s.mem.readSize .q (p + 24#64) := word 24 (by decide)
  change (⟨t.mem.readSize .q p, t.mem.readSize .q (p + 8#64), t.mem.readSize .q (p + 16#64),
    t.mem.readSize .q (p + 24#64)⟩ : Words) = ⟨s.mem.readSize .q p, s.mem.readSize .q (p + 8#64),
    s.mem.readSize .q (p + 16#64), s.mem.readSize .q (p + 24#64)⟩
  rw [zero, a, b, c]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem encoderSaved_inputField {windows root auth s}
    (memory : CallerEncoderStartMemory windows root auth s)
    (before : CallerEncoderStart windows root auth s) (o : Nat) (fit : o + 32 ≤ 128) :
    fieldAt (encodeSaved s) (encodeLocalFloor (encodeSaved s) + BitVec.ofNat 64 (432 + o)) =
      fieldAt s (s.regs.get .rsi + BitVec.ofNat 64 o) := by
  have p : s.regs.get .rsi = encodeLocalFloor (encodeSaved s) + BitVec.ofNat 64 432 := by
    rw [← before.source, before.point]
    exact localFieldPosition (encodeSaved s) 224
  rw [p, BitVec.add_assoc, ← BitVec.ofNat_add]
  have same : memoryWords (encodeSaved s) (encodeLocalFloor (encodeSaved s) + BitVec.ofNat 64 (432 + o)) =
      memoryWords s (encodeLocalFloor (encodeSaved s) + BitVec.ofNat 64 (432 + o)) := by
    apply callerWords_kept
    intro j
    have byte := encoderSaved_keepsInputByte memory (o + j.val) (by have := j.isLt; omega)
    rw [p, BitVec.add_assoc, ← BitVec.ofNat_add] at byte
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    simpa only [Nat.add_assoc] using byte
  exact congrArg Words.bytes same

set_option maxRecDepth 8192 in
set_option maxHeartbeats 14000000 in
private theorem callerEncoderZ_value {windows root auth s}
    (memory : CallerEncoderStartMemory windows root auth s)
    (body : CallerEncoderBody windows root auth s) :
    fieldAt (encPowerEntry s) ((encPowerEntry s).regs.get .rdi) = (encodingPoint s).z := by
  let saved := encodeSaved s
  have z : fieldAt (encPowerEntry s) ((encPowerEntry s).regs.get .rdi) = (encodingPoint s).z := by
    have addr : (encPowerEntry s).regs.get .rdi = encodeLocalFloor saved + 496#64 := by
      rw [body.power.native.arguments.dest, EncodeCall.destination, body.start.point, BitVec.add_assoc]
      exact localFieldPosition saved 288
    rw [addr, branchField body.power.native body.start.live 496 (by decide) (by decide)]
    exact encoderSaved_inputField memory body.start 64 (by decide)
  exact z

private theorem encodePower_eq (base : Val) (s : Cpu) :
    encodePowered base s = encodeAfter .power base (encodeSaved s) := rfl

private theorem affineX_readsPoint {windows root auth} {saved p : Cpu}
    (power : EncoderPowerRun windows root auth saved)
    (affineX : EncoderLeafResult windows root auth .affineX p)
    (savedLive : saved.ms = none) (pLive : p.ms = none)
    (point : p.regs.get .rbp = saved.regs.get .rsp + 224#64)
    (pStack : p.regs.get .rsp = saved.regs.get .rsp)
    (pEq : p = encodeAfter .power (imageBase windows root .pointEncode) saved) :
    fieldAt (encodeCallEntry .affineX p) ((encodeCallEntry .affineX p).regs.get .rsi) =
      fieldAt saved (encodeLocalFloor saved + 432#64) := by
  have argument := affineX.arguments.left.trans
    (point.trans ((congrArg (· + 224#64) pStack.symm).trans (localFieldPosition p 224)))
  calc
    fieldAt (encodeCallEntry .affineX p) ((encodeCallEntry .affineX p).regs.get .rsi) =
        fieldAt (encodeCallEntry .affineX p) (encodeLocalFloor p + 432#64) :=
      congrArg (fieldAt (encodeCallEntry .affineX p)) argument
    _ = fieldAt p (encodeLocalFloor p + 432#64) := branchField affineX pLive 432 (by decide) (by decide)
    _ = fieldAt p (encodeLocalFloor saved + 432#64) :=
      congrArg (fun floor => fieldAt p (floor + 432#64)) (floorEq pStack)
    _ = fieldAt (encodeAfter .power (imageBase windows root .pointEncode) saved) (encodeLocalFloor saved + 432#64) :=
      congrArg (fun cpu => fieldAt cpu (encodeLocalFloor saved + 432#64)) pEq
    _ = fieldAt saved (encodeLocalFloor saved + 432#64) :=
      powerField power savedLive 432 (by decide) (by decide)

private theorem savedX_input {windows root auth s}
    (memory : CallerEncoderStartMemory windows root auth s) (before : CallerEncoderStart windows root auth s) :
    fieldAt (encodeSaved s) (encodeLocalFloor (encodeSaved s) + 432#64) = (encodingPoint s).x := by
  simpa only [BitVec.add_zero] using encoderSaved_inputField memory before 0 (by decide)

set_option maxRecDepth 8192 in
private theorem callerEncoderX_value {windows root auth s}
    (memory : CallerEncoderStartMemory windows root auth s)
    (body : CallerEncoderBody windows root auth s) :
    let base := imageBase windows root .pointEncode
    fieldAt (encXEntry base s) ((encXEntry base s).regs.get .rsi) = (encodingPoint s).x :=
  (affineX_readsPoint body.power body.affineX.native body.start.live body.power.native.live
    (body.power.native.point.trans body.start.point) body.power.native.stack (encodePower_eq _ s)).trans
    (savedX_input memory body.start)

private theorem affineY_readsPoint {windows root auth} {saved p x : Cpu}
    (power : EncoderPowerRun windows root auth saved)
    (affineX : EncoderAffineRun windows root auth .affineX p)
    (affineY : EncoderLeafResult windows root auth .affineY x)
    (savedLive : saved.ms = none) (pLive : p.ms = none) (xLive : x.ms = none)
    (point : x.regs.get .rbp = saved.regs.get .rsp + 224#64)
    (pStack : p.regs.get .rsp = saved.regs.get .rsp) (xStack : x.regs.get .rsp = p.regs.get .rsp)
    (pEq : p = encodeAfter .power (imageBase windows root .pointEncode) saved)
    (xEq : x = encodeAfter .affineX (imageBase windows root .pointEncode) p) :
    fieldAt (encodeCallEntry .affineY x) ((encodeCallEntry .affineY x).regs.get .rsi) =
      fieldAt saved (encodeLocalFloor saved + 464#64) := by
  have pointOff : x.regs.get .rbp + 32#64 = x.regs.get .rsp + 256#64 := by
    rw [point, xStack, pStack, BitVec.add_assoc]
    rfl
  have argument := affineY.arguments.left.trans (pointOff.trans (localFieldPosition x 256))
  calc
    fieldAt (encodeCallEntry .affineY x) ((encodeCallEntry .affineY x).regs.get .rsi) =
        fieldAt (encodeCallEntry .affineY x) (encodeLocalFloor x + 464#64) :=
      congrArg (fieldAt (encodeCallEntry .affineY x)) argument
    _ = fieldAt x (encodeLocalFloor x + 464#64) := branchField affineY xLive 464 (by decide) (by decide)
    _ = fieldAt x (encodeLocalFloor p + 464#64) :=
      congrArg (fun floor => fieldAt x (floor + 464#64)) (floorEq xStack)
    _ = fieldAt (encodeAfter .affineX (imageBase windows root .pointEncode) p) (encodeLocalFloor p + 464#64) :=
      congrArg (fun cpu => fieldAt cpu (encodeLocalFloor p + 464#64)) xEq
    _ = fieldAt p (encodeLocalFloor p + 464#64) :=
      affineField affineX pLive 464 (by decide) (by decide) (Or.inr (by decide))
    _ = fieldAt p (encodeLocalFloor saved + 464#64) :=
      congrArg (fun floor => fieldAt p (floor + 464#64)) (floorEq pStack)
    _ = fieldAt (encodeAfter .power (imageBase windows root .pointEncode) saved) (encodeLocalFloor saved + 464#64) :=
      congrArg (fun cpu => fieldAt cpu (encodeLocalFloor saved + 464#64)) pEq
    _ = fieldAt saved (encodeLocalFloor saved + 464#64) :=
      powerField power savedLive 464 (by decide) (by decide)

private theorem encodeX_eq (base : Val) (s : Cpu) :
    encodeX base s = encodeAfter .affineX base (encodePowered base s) := rfl

set_option maxRecDepth 8192 in
private theorem callerEncoderY_value {windows root auth s}
    (memory : CallerEncoderStartMemory windows root auth s)
    (body : CallerEncoderBody windows root auth s) :
    let base := imageBase windows root .pointEncode
    fieldAt (encYEntry base s) ((encYEntry base s).regs.get .rsi) = (encodingPoint s).y :=
  (affineY_readsPoint body.power body.affineX body.affineY.native body.start.live body.power.native.live
    body.affineX.native.live (body.affineX.native.point.trans (body.power.native.point.trans body.start.point))
    body.power.native.stack body.affineX.native.stack (encodePower_eq _ s) (encodeX_eq _ s)).trans
    (encoderSaved_inputField memory body.start 32 (by decide))

private theorem rsp_inLocalFloor (s : Cpu) : s.regs.get .rsp = encodeLocalFloor s + 208#64 := by
  simpa only [BitVec.add_zero] using localFieldPosition s 0

private theorem affineX_readsInverse {windows root auth} {saved p : Cpu}
    (power : EncoderLeafResult windows root auth .power saved)
    (affineX : EncoderLeafResult windows root auth .affineX p) (pLive : p.ms = none)
    (pStack : p.regs.get .rsp = saved.regs.get .rsp) :
    fieldAt (encodeCallEntry .affineX p) ((encodeCallEntry .affineX p).regs.get .rdx) =
      fieldAt p ((encodeCallEntry .power saved).regs.get .rdx) := by
  have fromArg := affineX.arguments.right.trans (rsp_inLocalFloor p)
  have toArg := power.arguments.right.trans (rsp_inLocalFloor saved)
  calc
    fieldAt (encodeCallEntry .affineX p) ((encodeCallEntry .affineX p).regs.get .rdx) =
        fieldAt (encodeCallEntry .affineX p) (encodeLocalFloor p + 208#64) :=
      congrArg (fieldAt (encodeCallEntry .affineX p)) fromArg
    _ = fieldAt p (encodeLocalFloor p + 208#64) := branchField affineX pLive 208 (by decide) (by decide)
    _ = fieldAt p (encodeLocalFloor saved + 208#64) :=
      congrArg (fun floor => fieldAt p (floor + 208#64)) (floorEq pStack)
    _ = fieldAt p ((encodeCallEntry .power saved).regs.get .rdx) := congrArg (fieldAt p) toArg.symm

set_option maxRecDepth 8192 in
private theorem callerEncoderInverseX_value {windows root auth s}
    (body : CallerEncoderBody windows root auth s) :
    let base := imageBase windows root .pointEncode
    fieldAt (encXEntry base s) ((encXEntry base s).regs.get .rdx) = encodingInverse base s :=
  affineX_readsInverse body.power.native body.affineX.native body.power.native.live body.power.native.stack

private theorem affineY_readsInverse {windows root auth} {saved p x : Cpu}
    (power : EncoderLeafResult windows root auth .power saved)
    (affineX : EncoderAffineRun windows root auth .affineX p)
    (affineY : EncoderLeafResult windows root auth .affineY x) (pLive : p.ms = none) (xLive : x.ms = none)
    (pStack : p.regs.get .rsp = saved.regs.get .rsp) (xStack : x.regs.get .rsp = p.regs.get .rsp)
    (xEq : x = encodeAfter .affineX (imageBase windows root .pointEncode) p) :
    fieldAt (encodeCallEntry .affineY x) ((encodeCallEntry .affineY x).regs.get .rdx) =
      fieldAt p ((encodeCallEntry .power saved).regs.get .rdx) := by
  have fromArg := affineY.arguments.right.trans (rsp_inLocalFloor x)
  have toArg := power.arguments.right.trans (rsp_inLocalFloor saved)
  calc
    fieldAt (encodeCallEntry .affineY x) ((encodeCallEntry .affineY x).regs.get .rdx) =
        fieldAt (encodeCallEntry .affineY x) (encodeLocalFloor x + 208#64) :=
      congrArg (fieldAt (encodeCallEntry .affineY x)) fromArg
    _ = fieldAt x (encodeLocalFloor x + 208#64) := branchField affineY xLive 208 (by decide) (by decide)
    _ = fieldAt x (encodeLocalFloor p + 208#64) :=
      congrArg (fun floor => fieldAt x (floor + 208#64)) (floorEq xStack)
    _ = fieldAt (encodeAfter .affineX (imageBase windows root .pointEncode) p) (encodeLocalFloor p + 208#64) :=
      congrArg (fun cpu => fieldAt cpu (encodeLocalFloor p + 208#64)) xEq
    _ = fieldAt p (encodeLocalFloor p + 208#64) :=
      affineField affineX pLive 208 (by decide) (by decide) (Or.inl (by decide))
    _ = fieldAt p (encodeLocalFloor saved + 208#64) :=
      congrArg (fun floor => fieldAt p (floor + 208#64)) (floorEq pStack)
    _ = fieldAt p ((encodeCallEntry .power saved).regs.get .rdx) := congrArg (fieldAt p) toArg.symm

set_option maxRecDepth 8192 in
private theorem callerEncoderInverseY_value {windows root auth s}
    (body : CallerEncoderBody windows root auth s) :
    let base := imageBase windows root .pointEncode
    fieldAt (encYEntry base s) ((encYEntry base s).regs.get .rdx) = encodingInverse base s :=
  affineY_readsInverse body.power.native body.affineX body.affineY.native body.power.native.live
    body.affineX.native.live body.power.native.stack body.affineX.native.stack (encodeX_eq _ s)

private theorem freezeX_readsProduct {windows root auth} {p x y : Cpu}
    (affineX : EncoderLeafResult windows root auth .affineX p)
    (affineY : EncoderAffineRun windows root auth .affineY x)
    (freezeX : EncoderLeafResult windows root auth .freezeX y)
    (liveX : x.ms = none) (liveY : y.ms = none)
    (xStack : x.regs.get .rsp = p.regs.get .rsp) (yStack : y.regs.get .rsp = x.regs.get .rsp)
    (yEq : y = encodeAfter .affineY (imageBase windows root .pointEncode) x) :
    fieldAt (encodeCallEntry .freezeX y) ((encodeCallEntry .freezeX y).regs.get .rsi) =
      fieldAt x ((encodeCallEntry .affineX p).regs.get .rdi) := by
  have fromArgument := freezeX.arguments.left.trans (localFieldPosition y 32)
  have toArgument := affineX.arguments.dest.trans (localFieldPosition p 32)
  calc
    fieldAt (encodeCallEntry .freezeX y) ((encodeCallEntry .freezeX y).regs.get .rsi) =
        fieldAt (encodeCallEntry .freezeX y) (encodeLocalFloor y + 240#64) :=
      congrArg (fieldAt (encodeCallEntry .freezeX y)) fromArgument
    _ = fieldAt y (encodeLocalFloor y + 240#64) :=
      branchField freezeX liveY 240 (by decide) (by decide)
    _ = fieldAt y (encodeLocalFloor x + 240#64) :=
      congrArg (fun floor => fieldAt y (floor + 240#64)) (floorEq yStack)
    _ = fieldAt (encodeAfter .affineY (imageBase windows root .pointEncode) x) (encodeLocalFloor x + 240#64) :=
      congrArg (fun cpu => fieldAt cpu (encodeLocalFloor x + 240#64)) yEq
    _ = fieldAt x (encodeLocalFloor x + 240#64) :=
      affineField affineY liveX 240 (by decide) (by decide) (Or.inl (by decide))
    _ = fieldAt x (encodeLocalFloor p + 240#64) :=
      congrArg (fun floor => fieldAt x (floor + 240#64)) (floorEq xStack)
    _ = fieldAt x ((encodeCallEntry .affineX p).regs.get .rdi) := congrArg (fieldAt x) toArgument.symm

private theorem encodeYR_eq (base : Val) (s : Cpu) :
    encodeY base s = encodeAfter .affineY base (encodeX base s) := rfl

set_option maxRecDepth 8192 in
private theorem callerEncoderRawX_value {windows root auth s}
    (body : CallerEncoderBody windows root auth s) :
    let base := imageBase windows root .pointEncode
    fieldAt (encFreezeXEntry base s) ((encFreezeXEntry base s).regs.get .rsi) = encodingXProduct base s :=
  freezeX_readsProduct body.affineX.native body.affineY body.freezeX.native body.affineX.native.live
    body.affineY.native.live body.affineX.native.stack body.affineY.native.stack (encodeYR_eq _ s)

private theorem freezeY_readsProduct {windows root auth} {x y cx : Cpu}
    (affineY : EncoderLeafResult windows root auth .affineY x)
    (freezeX : EncoderFreezeRun windows root auth .freezeX y)
    (freezeY : EncoderLeafResult windows root auth .freezeY cx)
    (liveY : y.ms = none) (liveCX : cx.ms = none)
    (yStack : y.regs.get .rsp = x.regs.get .rsp) (cxStack : cx.regs.get .rsp = y.regs.get .rsp)
    (cxEq : cx = encodeAfter .freezeX (imageBase windows root .pointEncode) y) :
    fieldAt (encodeCallEntry .freezeY cx) ((encodeCallEntry .freezeY cx).regs.get .rsi) =
      fieldAt y ((encodeCallEntry .affineY x).regs.get .rdi) := by
  have fromArgument := freezeY.arguments.left.trans (localFieldPosition cx 64)
  have toArgument := affineY.arguments.dest.trans (localFieldPosition x 64)
  have frozen : fieldAt (encodeAfter .freezeX (imageBase windows root .pointEncode) y)
      (encodeLocalFloor y + 272#64) = fieldAt y (encodeLocalFloor y + 272#64) := by
    apply encoderAtField_kept 272
    intro j
    exact encoderFreeze_keepsByte freezeX liveY (272 + j.val) (by omega)
      (by have := j.isLt; omega) (Or.inr (by change 240 + 32 ≤ 272 + j.val; omega))
  calc
    fieldAt (encodeCallEntry .freezeY cx) ((encodeCallEntry .freezeY cx).regs.get .rsi) =
        fieldAt (encodeCallEntry .freezeY cx) (encodeLocalFloor cx + 272#64) :=
      congrArg (fieldAt (encodeCallEntry .freezeY cx)) fromArgument
    _ = fieldAt cx (encodeLocalFloor cx + 272#64) := branchField freezeY liveCX 272 (by decide) (by decide)
    _ = fieldAt cx (encodeLocalFloor y + 272#64) :=
      congrArg (fun floor => fieldAt cx (floor + 272#64)) (floorEq cxStack)
    _ = fieldAt (encodeAfter .freezeX (imageBase windows root .pointEncode) y) (encodeLocalFloor y + 272#64) :=
      congrArg (fun cpu => fieldAt cpu (encodeLocalFloor y + 272#64)) cxEq
    _ = fieldAt y (encodeLocalFloor y + 272#64) := frozen
    _ = fieldAt y (encodeLocalFloor x + 272#64) :=
      congrArg (fun floor => fieldAt y (floor + 272#64)) (floorEq yStack)
    _ = fieldAt y ((encodeCallEntry .affineY x).regs.get .rdi) := congrArg (fieldAt y) toArgument.symm

private theorem encodeFrozenX_eq (base : Val) (s : Cpu) :
    encodeFrozenX base s = encodeAfter .freezeX base (encodeY base s) := rfl

set_option maxRecDepth 8192 in
private theorem callerEncoderRawY_value {windows root auth s}
    (body : CallerEncoderBody windows root auth s) :
    let base := imageBase windows root .pointEncode
    fieldAt (encFreezeYEntry base s) ((encFreezeYEntry base s).regs.get .rsi) = encodingYProduct base s :=
  freezeY_readsProduct body.affineY.native body.freezeX body.freezeY.native body.affineY.native.live
    body.freezeX.native.live body.affineY.native.stack body.freezeX.native.stack (encodeFrozenX_eq _ s)

private theorem freezeY_preservesX {windows root auth} {y cx cy : Cpu}
    (freezeX : EncoderLeafResult windows root auth .freezeX y)
    (freezeY : EncoderFreezeRun windows root auth .freezeY cx)
    (live : cx.ms = none) (cxStack : cx.regs.get .rsp = y.regs.get .rsp)
    (cyStack : cy.regs.get .rsp = cx.regs.get .rsp)
    (cyEq : cy = encodeAfter .freezeY (imageBase windows root .pointEncode) cx) :
    encodeXLimb cy = memoryWords cx ((encodeCallEntry .freezeX y).regs.get .rdi) := by
  have source : cy.regs.get .rsp + 32#64 = encodeLocalFloor cx + 240#64 :=
    (congrArg (· + 32#64) cyStack).trans (localFieldPosition cx 32)
  have target := freezeX.arguments.dest.trans ((localFieldPosition y 32).trans
    (congrArg (· + 240#64) (floorEq cxStack).symm))
  have same : memoryWords (encodeAfter .freezeY (imageBase windows root .pointEncode) cx)
      (encodeLocalFloor cx + 240#64) = memoryWords cx (encodeLocalFloor cx + 240#64) := by
    apply callerWords_kept
    intro j
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 240 = 240#64 from rfl, ← BitVec.ofNat_add]
    exact encoderFreeze_keepsByte freezeY live (240 + j.val) (by omega)
      (by have := j.isLt; omega) (Or.inl (by change 240 + j.val < 272; have := j.isLt; omega))
  calc
    encodeXLimb cy = memoryWords cy (encodeLocalFloor cx + 240#64) := congrArg (memoryWords cy) source
    _ = memoryWords (encodeAfter .freezeY (imageBase windows root .pointEncode) cx)
        (encodeLocalFloor cx + 240#64) :=
      congrArg (fun cpu => memoryWords cpu (encodeLocalFloor cx + 240#64)) cyEq
    _ = memoryWords cx (encodeLocalFloor cx + 240#64) := same
    _ = memoryWords cx ((encodeCallEntry .freezeX y).regs.get .rdi) := congrArg (memoryWords cx) target.symm

private theorem encodeFrozenY_eq (base : Val) (s : Cpu) :
    encodeFrozenY base s = encodeAfter .freezeY base (encodeFrozenX base s) := rfl

set_option maxRecDepth 8192 in
private theorem callerEncoderSavedX_value {windows root auth s}
    (body : CallerEncoderBody windows root auth s) :
    let base := imageBase windows root .pointEncode
    encodeXLimb (encodeFrozenY base s) = memoryWords (encodeFrozenX base s) ((encFreezeXEntry base s).regs.get .rdi) :=
  freezeY_preservesX body.freezeX.native body.freezeY body.freezeX.native.live body.freezeX.native.stack
    body.freezeY.native.stack (encodeFrozenY_eq _ s)

private theorem freezeY_readsResult {windows root auth} {cx cy : Cpu}
    (freezeY : EncoderLeafResult windows root auth .freezeY cx)
    (stack : cy.regs.get .rsp = cx.regs.get .rsp) :
    encodeYLimb cy = memoryWords cy ((encodeCallEntry .freezeY cx).regs.get .rdi) :=
  congrArg (memoryWords cy) ((congrArg (· + 64#64) stack).trans freezeY.arguments.dest.symm)

set_option maxRecDepth 8192 in
private theorem callerEncoderSavedY_value {windows root auth s}
    (body : CallerEncoderBody windows root auth s) :
    let base := imageBase windows root .pointEncode
    encodeYLimb (encodeFrozenY base s) = memoryWords (encodeFrozenY base s) ((encFreezeYEntry base s).regs.get .rdi) :=
  freezeY_readsResult body.freezeY.native body.freezeY.native.stack

set_option maxRecDepth 8192 in
set_option maxHeartbeats 14000000 in
theorem callerEncoderBody_values {windows root auth s}
    (memory : CallerEncoderStartMemory windows root auth s)
    (body : CallerEncoderBody windows root auth s) :
    CallerEncoderBodyValues (imageBase windows root .pointEncode) s :=
  ⟨callerEncoderZ_value memory body,
    callerEncoderX_value memory body,
    callerEncoderY_value memory body,
    callerEncoderInverseX_value body,
    callerEncoderInverseY_value body,
    callerEncoderRawX_value body,
    callerEncoderRawY_value body,
    callerEncoderSavedX_value body,
    callerEncoderSavedY_value body⟩

end Crypto.Ed25519.PublicKey.X86_64
