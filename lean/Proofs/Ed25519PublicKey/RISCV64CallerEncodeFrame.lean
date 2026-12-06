import Proofs.Ed25519PublicKey.RISCV64CallerEncodeGeometry

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.HMACSHA256.ARM64 (writeWords_outside read64_eq_of_cells)
open Crypto.ARM64.Imported (address_reconstruct address_delta write64_cells_outside)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

theorem outsideSubspan (p base : Addr) (whole off bytes : Nat)
    (small : whole ≤ 2^64) (fit : off + bytes ≤ whole)
    (away : whole ≤ (p - base).toNat) : bytes ≤ (p - (base + BitVec.ofNat 64 off)).toNat := by
  let d := (p - (base + BitVec.ofNat 64 off)).toNat
  change bytes ≤ d
  by_contra! near
  have h : base + BitVec.ofNat 64 off + BitVec.ofNat 64 d = p := address_reconstruct _ p
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
  rw [← h, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at away
  omega

private theorem coreRelative (sp : Addr) :
    sp - 112#64 = sp - 240#64 + 128#64 ∧
    sp - 176#64 = sp - 240#64 + 64#64 ∧
    sp - 176#64 + 32#64 = sp - 240#64 + 96#64 ∧
    sp - 176#64 - 64#64 = sp - 240#64 ∧
    sp = sp - 240#64 + 240#64 ∧
    sp + 32#64 = sp - 240#64 + 272#64 ∧
    sp + 64#64 = sp - 240#64 + 304#64 ∧
    sp - 64#64 = sp - 240#64 + 176#64 := by
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [show -240#64 + 240#64 = 0#64 from rfl, BitVec.add_zero]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem encoderPowerOutside (s : CPU) (a : EncoderOperands s) (p : Addr)
    (away : 336 ≤ (p - (reservedStack s 96 - 240#64)).toNat) :
    PowerCellOutside (encodePowerEntry s) p := by
  let sp := reservedStack s 96
  let t := encodePowerEntry s
  have r := coreRelative sp
  have span (off width : Nat) (fit : off + width ≤ 336) :
      width ≤ (p - (sp - 240#64 + BitVec.ofNat 64 off)).toNat :=
    outsideSubspan p _ 336 off width (by decide) fit away
  have zero : 64 ≤ (p - (sp - 240#64)).toNat := (by decide : 64 ≤ 336).trans away
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [savedBase, show t.reg 2#5 = _ from a.powerSP, r.1]
    exact span 128 104 (by decide)
  · rw [reservedStack, show t.reg 2#5 = _ from a.powerSP, show BitVec.ofNat 64 (112 + 64) = 176#64 from rfl, r.2.1]
    exact span 64 32 (by decide)
  · rw [reservedStack, show t.reg 2#5 = _ from a.powerSP, show BitVec.ofNat 64 (112 + 64) = 176#64 from rfl, r.2.2.1]
    exact span 96 32 (by decide)
  · rw [reservedStack, show t.reg 2#5 = _ from a.powerSP, show BitVec.ofNat 64 (112 + 64) = 176#64 from rfl,
      r.2.2.2.1]
    exact zero
  · rw [show t.reg 10#5 = sp from a.powerOutput, r.2.2.2.2.1]
    exact span 240 32 (by decide)

theorem encoderMulCell (k : EncodeCallKind) (s : CPU) (p : Addr)
    (link : ((execute k.program s).reg 1#5).toNat % 2 = 0)
    (away : fieldOutside .mul (execute k.program s) p) :
    (execute FieldOperation.mul.program (execute k.program s)).mem.cells p = s.mem.cells p := by
  have mem := (encodeCall_args k s).memory
  exact ((field_result .mul _ link).memory p away).trans (congrArg (fun m : Arm64.Memory => m.cells p) mem)

private theorem freezeOutside (s : CPU) (p : Addr) (outside : 32 ≤ (p - s.reg 10#5).toNat) :
    (freezeReturned s).mem.cells p = s.mem.cells p := by
  have split (off : Nat) (fit : off + 8 ≤ 32) : 8 ≤
      (p - (s.reg 10#5 + BitVec.ofNat 64 off)).toNat :=
    outsideSubspan p (s.reg 10#5) 32 off 8 (by decide) fit outside
  rw [freezeReturned, (Crypto.Ed25519.Freeze.RISCV64.serial s).1, Crypto.X25519.Add.RISCV64.writeWords]
  have d24 : 8 ≤ (p - (s.reg 10#5 + 24)).toNat := split 24 (by decide)
  have d16 : 8 ≤ (p - (s.reg 10#5 + 16)).toNat := split 16 (by decide)
  have d8 : 8 ≤ (p - (s.reg 10#5 + 8)).toNat := split 8 (by decide)
  rw [write64_cells_outside _ _ _ _ d24, write64_cells_outside _ _ _ _ d16,
    write64_cells_outside _ _ _ _ d8, write64_cells_outside _ _ _ _ (by omega : 8 ≤ (p - s.reg 10#5).toNat)]

theorem encoderFreezeCell (k : EncodeCallKind) (s : CPU) (p : Addr)
    (away : 32 ≤ (p - (execute k.program s).reg 10#5).toNat) :
    (freezeReturned (execute k.program s)).mem.cells p = s.mem.cells p :=
  (freezeOutside (execute k.program s) p away).trans
    (congrArg (fun m : Arm64.Memory => m.cells p) (encodeCall_args k s).memory)

theorem encoderAfterPower_keeps (s : CPU) (a : EncoderOperands s) (geometry : PowerInputCopyGeometry (encodePowerEntry s))
    (even : (encodePowerEntry s).pc.toNat % 2 = 0) (p : Addr)
    (outside : PowerCellOutside (encodePowerEntry s) p) :
    (encodeReciprocal s).mem.cells p = (encodeSaved s).mem.cells p :=
  (callerPower_preservesCell _ even (a.powerOutput.trans a.powerSP.symm) geometry p outside).trans
    (congrArg (fun m : Arm64.Memory => m.cells p) (encodeCall_args .power (encodeSaved s)).memory)

private theorem xStarted (s : CPU) : encodeXEntry s = execute EncodeCallKind.xProduct.program (encodeReciprocal s) := rfl
private theorem yStarted (s : CPU) : encodeYEntry s = execute EncodeCallKind.yProduct.program (encodeRawX s) := rfl
private theorem xfStarted (s : CPU) : encodeFreezeXEntry s = execute EncodeCallKind.xFreeze.program (encodeRawY s) := rfl
private theorem yfStarted (s : CPU) : encodeFreezeYEntry s = execute EncodeCallKind.yFreeze.program (encodeCanonicalX s) := rfl
private theorem xFinished (s : CPU) : encodeRawX s = execute FieldOperation.mul.program (encodeXEntry s) := rfl
private theorem yFinished (s : CPU) : encodeRawY s = execute FieldOperation.mul.program (encodeYEntry s) := rfl
private theorem xfFinished (s : CPU) : encodeCanonicalX s = freezeReturned (encodeFreezeXEntry s) := rfl
private theorem yfFinished (s : CPU) : encodeCanonicalY s = freezeReturned (encodeFreezeYEntry s) := rfl

attribute [local irreducible] encodeSaved encodePowerEntry encodeReciprocal encodeXEntry encodeYEntry
  encodeRawX encodeRawY encodeFreezeXEntry encodeFreezeYEntry encodeCanonicalX encodeCanonicalY

set_option maxRecDepth 8192 in
theorem encoderAfterX_keeps (s : CPU) (a : EncoderOperands s)
    (even : ((encodeXEntry s).reg 1#5).toNat % 2 = 0) (p : Addr)
    (dest : 32 ≤ (p - (reservedStack s 96 + 32#64)).toNat)
    (scratch : 64 ≤ (p - (reservedStack s 96 - 64#64)).toNat) :
    (encodeRawX s).mem.cells p = (encodeReciprocal s).mem.cells p := by
  have outside : fieldOutside .mul (encodeXEntry s) p := by
    unfold fieldOutside
    rw [a.xOutput, a.xSP]
    exact ⟨dest, fun _ => scratch⟩
  rw [xFinished, xStarted] 
  rw [xStarted] at even outside
  exact encoderMulCell .xProduct (encodeReciprocal s) p even outside

set_option maxRecDepth 8192 in
theorem encoderAfterY_keeps (s : CPU) (a : EncoderOperands s)
    (even : ((encodeYEntry s).reg 1#5).toNat % 2 = 0) (p : Addr)
    (dest : 32 ≤ (p - (reservedStack s 96 + 64#64)).toNat)
    (scratch : 64 ≤ (p - (reservedStack s 96 - 64#64)).toNat) :
    (encodeRawY s).mem.cells p = (encodeRawX s).mem.cells p := by
  have outside : fieldOutside .mul (encodeYEntry s) p := by
    unfold fieldOutside
    rw [a.yOutput, a.ySP]
    exact ⟨dest, fun _ => scratch⟩
  rw [yFinished, yStarted]
  rw [yStarted] at even outside
  exact encoderMulCell .yProduct (encodeRawX s) p even outside

set_option maxRecDepth 8192 in
theorem encoderAfterFreezeX_keeps (s : CPU) (a : EncoderOperands s) (p : Addr)
    (away : 32 ≤ (p - (reservedStack s 96 + 32#64)).toNat) :
    (encodeCanonicalX s).mem.cells p = (encodeRawY s).mem.cells p := by
  have cell : 32 ≤ (p - (encodeFreezeXEntry s).reg 10#5).toNat := by rw [a.xFreezeOutput]; exact away
  rw [xfFinished, xfStarted]
  rw [xfStarted] at cell
  exact encoderFreezeCell .xFreeze (encodeRawY s) p cell

set_option maxRecDepth 8192 in
theorem encoderAfterFreezeY_keeps (s : CPU) (a : EncoderOperands s) (p : Addr)
    (away : 32 ≤ (p - (reservedStack s 96 + 64#64)).toNat) :
    (encodeCanonicalY s).mem.cells p = (encodeCanonicalX s).mem.cells p := by
  have cell : 32 ≤ (p - (encodeFreezeYEntry s).reg 10#5).toNat := by rw [a.yFreezeOutput]; exact away
  rw [yfFinished, yfStarted]
  rw [yfStarted] at cell
  exact encoderFreezeCell .yFreeze (encodeCanonicalX s) p cell

theorem encoderBody_preservesCell (s : CPU) (a : EncoderOperands s)
    (geometry : PowerInputCopyGeometry (encodePowerEntry s))
    (powerEven : (encodePowerEntry s).pc.toNat % 2 = 0)
    (xEven : ((encodeXEntry s).reg 1#5).toNat % 2 = 0)
    (yEven : ((encodeYEntry s).reg 1#5).toNat % 2 = 0) (p : Addr)
    (away : 336 ≤ (p - (reservedStack s 96 - 240#64)).toNat) :
    (encodeCanonicalY s).mem.cells p = (encodeSaved s).mem.cells p := by
  let sp := reservedStack s 96
  have r := coreRelative sp
  have span (off width : Nat) (fit : off + width ≤ 336) :
      width ≤ (p - (sp - 240#64 + BitVec.ofNat 64 off)).toNat :=
    outsideSubspan p _ 336 off width (by decide) fit away
  have x : 32 ≤ (p - (sp + 32#64)).toNat := r.2.2.2.2.2.1.symm ▸ span 272 32 (by decide)
  have y : 32 ≤ (p - (sp + 64#64)).toNat := r.2.2.2.2.2.2.1.symm ▸ span 304 32 (by decide)
  have scratch : 64 ≤ (p - (sp - 64#64)).toNat := r.2.2.2.2.2.2.2.symm ▸ span 176 64 (by decide)
  exact (encoderAfterFreezeY_keeps s a p y).trans ((encoderAfterFreezeX_keeps s a p x).trans
    ((encoderAfterY_keeps s a yEven p y scratch).trans ((encoderAfterX_keeps s a xEven p x scratch).trans
      (encoderAfterPower_keeps s a geometry powerEven p (encoderPowerOutside s a p away)))))

end Crypto.Ed25519.PublicKey.RISCV64
