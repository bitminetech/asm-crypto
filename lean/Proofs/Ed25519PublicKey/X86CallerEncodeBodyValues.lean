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
theorem callerEncoderBody_values {windows root auth s}
    (memory : CallerEncoderStartMemory windows root auth s)
    (body : CallerEncoderBody windows root auth s) :
    CallerEncoderBodyValues (imageBase windows root .pointEncode) s := by
  let base := imageBase windows root .pointEncode
  let saved := encodeSaved s
  let p := encodePowered base s
  let x := encodeX base s
  let y := encodeY base s
  let cx := encodeFrozenX base s
  let cy := encodeFrozenY base s
  have pf : encodeLocalFloor p = encodeLocalFloor saved := floorEq body.power.native.stack
  have xf : encodeLocalFloor x = encodeLocalFloor p := floorEq body.affineX.native.stack
  have yf : encodeLocalFloor y = encodeLocalFloor x := floorEq body.affineY.native.stack
  have cf : encodeLocalFloor cx = encodeLocalFloor y := floorEq body.freezeX.native.stack
  have df : encodeLocalFloor cy = encodeLocalFloor cx := floorEq body.freezeY.native.stack
  have powerDst : (encPowerEntry s).regs.get .rdx = encodeLocalFloor saved + 208#64 := by
    rw [body.power.native.arguments.right, EncodeCall.secondInput]
    simpa only [BitVec.add_zero] using localFieldPosition saved 0
  have z : fieldAt (encPowerEntry s) ((encPowerEntry s).regs.get .rdi) = (encodingPoint s).z := by
    have addr : (encPowerEntry s).regs.get .rdi = encodeLocalFloor saved + 496#64 := by
      rw [body.power.native.arguments.dest, EncodeCall.destination, body.start.point, BitVec.add_assoc]
      exact localFieldPosition saved 288
    rw [addr, branchField body.power.native body.start.live 496 (by decide) (by decide)]
    exact encoderSaved_inputField memory body.start 64 (by decide)
  have pPoint : p.regs.get .rbp = saved.regs.get .rsi := body.power.native.point
  have xPoint : x.regs.get .rbp = p.regs.get .rbp := body.affineX.native.point
  have xAddr : (encXEntry base s).regs.get .rsi = encodeLocalFloor p + 432#64 := by
    rw [body.affineX.native.arguments.left, EncodeCall.firstInput, pPoint, body.start.point, ← body.power.native.stack]
    exact localFieldPosition p 224
  have xValue : fieldAt (encXEntry base s) ((encXEntry base s).regs.get .rsi) = (encodingPoint s).x := by
    rw [xAddr, branchField body.affineX.native body.power.native.live 432 (by decide) (by decide), pf,
      powerField body.power body.start.live 432 (by decide) (by decide)]
    simpa only [BitVec.add_zero] using encoderSaved_inputField memory body.start 0 (by decide)
  have yAddr : (encYEntry base s).regs.get .rsi = encodeLocalFloor x + 464#64 := by
    rw [body.affineY.native.arguments.left, EncodeCall.firstInput, xPoint,
      pPoint, body.start.point, ← body.power.native.stack, ← body.affineX.native.stack, BitVec.add_assoc]
    exact localFieldPosition x 256
  have yValue : fieldAt (encYEntry base s) ((encYEntry base s).regs.get .rsi) = (encodingPoint s).y := by
    rw [yAddr, branchField body.affineY.native body.affineX.native.live 464 (by decide) (by decide), xf,
      affineField body.affineX body.power.native.live 464 (by decide) (by decide) (Or.inr (by decide)),
      pf, powerField body.power body.start.live 464 (by decide) (by decide)]
    exact encoderSaved_inputField memory body.start 32 (by decide)
  have ixAddr : (encXEntry base s).regs.get .rdx = encodeLocalFloor p + 208#64 := by
    rw [body.affineX.native.arguments.right, EncodeCall.secondInput]
    simpa only [BitVec.add_zero] using localFieldPosition p 0
  have ix : fieldAt (encXEntry base s) ((encXEntry base s).regs.get .rdx) = encodingInverse base s := by
    rw [ixAddr, branchField body.affineX.native body.power.native.live 208 (by decide) (by decide), pf,
      encodingInverse, powerDst]
  have iyAddr : (encYEntry base s).regs.get .rdx = encodeLocalFloor x + 208#64 := by
    rw [body.affineY.native.arguments.right, EncodeCall.secondInput]
    simpa only [BitVec.add_zero] using localFieldPosition x 0
  have iy : fieldAt (encYEntry base s) ((encYEntry base s).regs.get .rdx) = encodingInverse base s := by
    rw [iyAddr, branchField body.affineY.native body.affineX.native.live 208 (by decide) (by decide), xf,
      affineField body.affineX body.power.native.live 208 (by decide) (by decide) (Or.inl (by decide)),
      pf, encodingInverse, powerDst]
  have rawXPtr : (encFreezeXEntry base s).regs.get .rsi = encodeLocalFloor y + 240#64 := by
    rw [body.freezeX.native.arguments.left, EncodeCall.firstInput, EncodeCall.destination]
    exact localFieldPosition y 32
  have dstX : (encXEntry base s).regs.get .rdi = encodeLocalFloor p + 240#64 := by
    rw [body.affineX.native.arguments.dest, EncodeCall.destination]
    exact localFieldPosition p 32
  have rawX : fieldAt (encFreezeXEntry base s) ((encFreezeXEntry base s).regs.get .rsi) = encodingXProduct base s := by
    rw [rawXPtr, branchField body.freezeX.native body.affineY.native.live 240 (by decide) (by decide), yf,
      affineField body.affineY body.affineX.native.live 240 (by decide) (by decide) (Or.inl (by decide)),
      xf, encodingXProduct, dstX]
  have rawYPtr : (encFreezeYEntry base s).regs.get .rsi = encodeLocalFloor cx + 272#64 := by
    rw [body.freezeY.native.arguments.left, EncodeCall.firstInput, EncodeCall.destination]
    exact localFieldPosition cx 64
  have dstY : (encYEntry base s).regs.get .rdi = encodeLocalFloor x + 272#64 := by
    rw [body.affineY.native.arguments.dest, EncodeCall.destination]
    exact localFieldPosition x 64
  have rawY : fieldAt (encFreezeYEntry base s) ((encFreezeYEntry base s).regs.get .rsi) = encodingYProduct base s := by
    rw [rawYPtr, branchField body.freezeY.native body.freezeX.native.live 272 (by decide) (by decide), cf,
      encodingYProduct, dstY, ← yf]
    apply encoderAtField_kept 272
    intro j
    exact encoderFreeze_keepsByte body.freezeX body.affineY.native.live (272 + j.val) (by omega)
      (by have := j.isLt; omega) (Or.inr (by change 240 + 32 ≤ 272 + j.val; omega))
  have sx : encodeXLimb cy = memoryWords cx ((encFreezeXEntry base s).regs.get .rdi) := by
    rw [encodeXLimb, body.freezeY.native.stack, body.freezeX.native.arguments.dest, EncodeCall.destination,
      localFieldPosition cx 32, localFieldPosition y 32, ← cf]
    apply callerWords_kept
    intro j
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 240 = 240#64 from rfl, ← BitVec.ofNat_add]
    exact encoderFreeze_keepsByte body.freezeY body.freezeX.native.live (240 + j.val) (by omega)
      (by have := j.isLt; omega) (Or.inl (by change 240 + j.val < 272; have := j.isLt; omega))
  have sy : encodeYLimb cy = memoryWords cy ((encFreezeYEntry base s).regs.get .rdi) := by
    rw [encodeYLimb, body.freezeY.native.stack, body.freezeY.native.arguments.dest, EncodeCall.destination]
  exact ⟨z, xValue, yValue, ix, iy, rawX, rawY, sx, sy⟩

end Crypto.Ed25519.PublicKey.X86_64
