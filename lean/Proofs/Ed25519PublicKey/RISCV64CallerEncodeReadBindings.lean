import Proofs.Ed25519PublicKey.RISCV64CallerEncodeABI
import Proofs.Ed25519PublicKey.RISCV64EncodePowerBinding

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)
open Crypto.ARM64.Imported (address_delta)
open Crypto.X25519.Add.RISCV64 (memoryWords)

private theorem sameField (a b : CPU) (p : Addr) (mem : b.mem = a.mem) :
    fieldAt b p = fieldAt a p := by
  apply fieldAt_agrees
  intro j
  rw [mem]

private theorem argumentsMemory (k : EncodeCallKind) (s : CPU) : (execute k.program s).mem = s.mem :=
  (encodeCall_args k s).memory

private theorem addrDelta (p a b : Addr) : p + a - (p + b) = a - b := by
  apply BitVec.sub_eq_iff_eq_add.mpr
  calc
    p + a = a + p := by ac_rfl
    _ = ((a - b) + b) + p := by rw [BitVec.sub_add_cancel]
    _ = (a - b) + (p + b) := by ac_rfl

private theorem callerPointAddr (s : CPU) (ptr : s.reg 11#5 = s.reg 2#5 + 64#64) :
    s.reg 11#5 = reservedStack s 96 + 272#64 := by
  rw [ptr, reservedStack]
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem pointBytesSaved (s : CPU) (ptr : s.reg 11#5 = s.reg 2#5 + 64#64)
    (off : Nat) (fit : off < 128) :
    (encodeSaved s).mem.cells (s.reg 11#5 + BitVec.ofNat 64 off) =
    s.mem.cells (s.reg 11#5 + BitVec.ofNat 64 off) := by
  rw [encoderSaved_cells]
  apply writeWords_outside
  rw [ptr, savedBase]
  have delta : s.reg 2#5 + 64#64 + BitVec.ofNat 64 off - (s.reg 2#5 - 112#64) =
      BitVec.ofNat 64 (176 + off) := by
    rw [BitVec.sub_eq_add_neg (s.reg 2#5) 112#64, BitVec.add_assoc, addrDelta, BitVec.ofNat_add]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_neg]
    calc
      64#64 + BitVec.ofNat 64 off + 112#64 = (64#64 + 112#64) + BitVec.ofNat 64 off := by ac_rfl
      _ = _ := rfl
  rw [delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem pointDelta (sp : Addr) (off : Nat) :
    sp + 272#64 + BitVec.ofNat 64 off - (sp - 240#64) = BitVec.ofNat 64 (512 + off) := by
  rw [BitVec.sub_eq_add_neg sp 240#64, BitVec.add_assoc, addrDelta, BitVec.ofNat_add]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_neg]
  calc
    272#64 + BitVec.ofNat 64 off + 240#64 = (272#64 + 240#64) + BitVec.ofNat 64 off := by ac_rfl
    _ = _ := rfl

private theorem zBeforePower (s : CPU) (a : EncoderOperands s) (bounds : CallerEncodeBounds s) :
    fieldAt (encodePowerEntry s) ((encodePowerEntry s).reg 10#5) = (encodingPoint s).z := by
  rw [a.powerInput]
  change fieldAt (encodePowerEntry s) (s.reg 11#5 + 64#64) = fieldAt s (s.reg 11#5 + 64#64)
  apply fieldAt_agrees
  intro j
  rw [show (encodePowerEntry s).mem = (encodeSaved s).mem from argumentsMemory .power (encodeSaved s), encoderSaved_cells]
  have p : s.reg 11#5 + 64#64 + BitVec.ofNat 64 j.val =
      s.reg 11#5 + BitVec.ofNat 64 (64 + j.val) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  -- The saved stack slots lie below the caller's point.
  have same := pointBytesSaved s bounds.point (64 + j.val) (by have := j.isLt; omega)
  rw [encoderSaved_cells, ← p] at same
  exact same

theorem pointBytesPowered (s : CPU) (a : EncoderOperands s) (geom : PowerInputCopyGeometry (encodePowerEntry s))
    (even : (encodePowerEntry s).pc.toNat % 2 = 0)
    (ptr : s.reg 11#5 = s.reg 2#5 + 64#64) (off : Nat) (fit : off < 128) :
    (encodeReciprocal s).mem.cells (s.reg 11#5 + BitVec.ofNat 64 off) =
    s.mem.cells (s.reg 11#5 + BitVec.ofNat 64 off) := by
  have whole : 336 ≤ (s.reg 11#5 + BitVec.ofNat 64 off - (reservedStack s 96 - 240#64)).toNat := by
    rw [callerPointAddr s ptr, pointDelta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  exact (encoderAfterPower_keeps s a geom even _ (encoderPowerOutside s a _ whole)).trans
    (pointBytesSaved s ptr off fit)

private theorem pointBytesAfterX (s : CPU) (a : EncoderOperands s)
    (even : ((encodeXEntry s).reg 1#5).toNat % 2 = 0)
    (ptr : s.reg 11#5 = s.reg 2#5 + 64#64) (off : Nat) (fit : off < 128) :
    (encodeRawX s).mem.cells (s.reg 11#5 + BitVec.ofNat 64 off) =
    (encodeReciprocal s).mem.cells (s.reg 11#5 + BitVec.ofNat 64 off) := by
  have move (a b : Addr) : a + BitVec.ofNat 64 off - b = a - b + BitVec.ofNat 64 off := by
    simp only [BitVec.sub_eq_add_neg]
    ac_rfl
  have small : off < 2^64 := by omega
  have x : s.reg 11#5 + BitVec.ofNat 64 off - (reservedStack s 96 + 32#64) =
      BitVec.ofNat 64 (240 + off) := by
    rw [callerPointAddr s ptr, BitVec.add_assoc, addrDelta, move,
      show 272#64 - 32#64 = 240#64 from rfl, BitVec.ofNat_add]
  have scratch : s.reg 11#5 + BitVec.ofNat 64 off - (reservedStack s 96 - 64#64) =
      BitVec.ofNat 64 (336 + off) := by
    rw [callerPointAddr s ptr, BitVec.sub_eq_add_neg (reservedStack s 96) 64#64,
      BitVec.add_assoc, addrDelta, move, show 272#64 - (-64#64) = 336#64 from rfl, BitVec.ofNat_add]
  apply encoderAfterX_keeps s a even
  · rw [x, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [scratch, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem spanOrder (base : Addr) (a b : Nat) (j : Fin 32) (width : Nat)
    (certificate : width ≤ (BitVec.ofNat 64 a + BitVec.ofNat 64 j.val - BitVec.ofNat 64 b).toNat) :
    width ≤ (base + BitVec.ofNat 64 a + BitVec.ofNat 64 j.val - (base + BitVec.ofNat 64 b)).toNat := by
  rw [BitVec.add_assoc, addrDelta]
  exact certificate

private theorem memoryWordsAgree (s t : CPU) (p : Addr)
    (cells : ∀ i : Fin 32, t.mem.cells (p + BitVec.ofNat 64 i.val) = s.mem.cells (p + BitVec.ofNat 64 i.val)) :
    memoryWords t p = memoryWords s p := by
  have word (i : Fin 4) :
      t.mem.read64 (p + wordOffset i.val) = s.mem.read64 (p + wordOffset i.val) := by
    apply read64_eq_of_cells
    intro j
    rw [wordOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact cells ⟨8 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩
  have zero : t.mem.read64 p = s.mem.read64 p := by simpa [wordOffset] using word 0
  simp only [memoryWords, zero, show t.mem.read64 (p + 8) = _ from word 1,
    show t.mem.read64 (p + 16) = _ from word 2, show t.mem.read64 (p + 24) = _ from word 3]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7500000 in
theorem encoderReadBindings_fromMemory (s : CPU) (flow : EncoderBodyFlow s) (b : CallerEncodeBounds s)
    (powerEven : (encodePowerEntry s).pc.toNat % 2 = 0)
    (xEven : ((encodeXEntry s).reg 1#5).toNat % 2 = 0) (yEven : ((encodeYEntry s).reg 1#5).toNat % 2 = 0) :
    EncodeReadBindings s := by
  let a := encoderOperands_fromFlow s flow
  let power := encoderPowerGeometry s flow a b.point
  let sp := reservedStack s 96
  have gap (i : Fin 32) :
      64 ≤ (sp + BitVec.ofNat 64 i.val - (sp - 64#64)).toNat := by
    rw [BitVec.sub_eq_add_neg sp 64#64, addrDelta]
    exact (show ∀ j : Fin 32, 64 ≤ (BitVec.ofNat 64 j.val - (-64#64)).toNat by decide +kernel) i
  have xMemory : (encodeXEntry s).mem = (encodeReciprocal s).mem := argumentsMemory .xProduct (encodeReciprocal s)
  have yMemory : (encodeYEntry s).mem = (encodeRawX s).mem := argumentsMemory .yProduct (encodeRawX s)
  have fxMemory : (encodeFreezeXEntry s).mem = (encodeRawY s).mem := argumentsMemory .xFreeze (encodeRawY s)
  have fyMemory : (encodeFreezeYEntry s).mem = (encodeCanonicalX s).mem := argumentsMemory .yFreeze (encodeCanonicalX s)
  have keepX (j : Fin 32) :
      (encodeRawY s).mem.cells (sp + 32#64 + BitVec.ofNat 64 j.val) =
      (encodeRawX s).mem.cells (sp + 32#64 + BitVec.ofNat 64 j.val) := by
    apply encoderAfterY_keeps s a yEven
    · exact spanOrder sp 32 64 j 32
        ((show ∀ i : Fin 32, 32 ≤ (32#64 + BitVec.ofNat 64 i.val - 64#64).toNat by decide +kernel) j)
    · rw [BitVec.sub_eq_add_neg sp 64#64, BitVec.add_assoc, addrDelta]
      exact (show ∀ i : Fin 32, 64 ≤ (32#64 + BitVec.ofNat 64 i.val - (-64#64)).toNat by decide +kernel) j
  have keepY (j : Fin 32) :
      (encodeCanonicalX s).mem.cells (sp + 64#64 + BitVec.ofNat 64 j.val) =
      (encodeRawY s).mem.cells (sp + 64#64 + BitVec.ofNat 64 j.val) :=
    encoderAfterFreezeX_keeps s a _
      (spanOrder sp 64 32 j 32
        ((show ∀ i : Fin 32, 32 ≤ (64#64 + BitVec.ofNat 64 i.val - 32#64).toNat by decide +kernel) j))
  refine ⟨zBeforePower s a b, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, flow.afterFreezeY.destination⟩
  · rw [a.xInput]
    change fieldAt (encodeXEntry s) (s.reg 11#5) = fieldAt s (s.reg 11#5)
    exact (sameField _ _ _ xMemory).trans (fieldAt_agrees _ _ _ (fun j => pointBytesPowered s a power powerEven b.point j.val (by have := j.isLt; omega)))
  · rw [a.yInput]
    change fieldAt (encodeYEntry s) (s.reg 11#5 + 32#64) = fieldAt s (s.reg 11#5 + 32#64)
    apply fieldAt_agrees
    intro j
    rw [yMemory, BitVec.add_assoc, ← BitVec.ofNat_add]
    have fit : 32 + j.val < 128 := by have := j.isLt; omega
    exact (pointBytesAfterX s a xEven b.point _ fit).trans (pointBytesPowered s a power powerEven b.point _ fit)
  · rw [a.xReciprocal, encodingInverse, a.powerOutput]
    exact sameField _ _ _ xMemory
  · rw [a.yReciprocal, encodingInverse, a.powerOutput]
    apply fieldAt_agrees
    intro j
    rw [yMemory]
    apply encoderAfterX_keeps s a xEven
    · simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
        spanOrder sp 0 32 j 32 ((show ∀ i : Fin 32, 32 ≤ (0#64 + BitVec.ofNat 64 i.val - 32#64).toNat by decide +kernel) j)
    · exact gap j
  · rw [a.xFreezeInput, encodingXProduct, a.xOutput]
    apply fieldAt_agrees
    intro j
    rw [fxMemory]
    exact keepX j
  · rw [a.yFreezeInput, encodingYProduct, a.yOutput]
    apply fieldAt_agrees
    intro j
    rw [fyMemory]
    exact keepY j
  · rw [encodeXLimb, flow.afterFreezeY.stack, a.xFreezeOutput]
    apply memoryWordsAgree
    intro j
    exact encoderAfterFreezeY_keeps s a _
      (spanOrder sp 32 64 j 32 ((show ∀ i : Fin 32, 32 ≤ (32#64 + BitVec.ofNat 64 i.val - 64#64).toNat by decide +kernel) j))
  · rw [encodeYLimb, flow.afterFreezeY.stack, a.yFreezeOutput]

end Crypto.Ed25519.PublicKey.RISCV64
