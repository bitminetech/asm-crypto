import Proofs.Secp256k1PointMul.X86SelectLoop

namespace Crypto.Secp256k1.PointMul.X86_64

open X86
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.X86_64 (byteView)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline (Authority Region)

set_option maxRecDepth 16000

theorem select_coordinates {s : Cpu} {bit : Bool} (e : SelectPrefixView s (selectPrefix s 12) 12 bit) :
    accumulator (selectPrefix s 12) = if bit then alternate s else accumulator s := by
  have word (i : Fin 12) :
      (byteView (selectPrefix s 12).mem).read64 (s.regs.get .rsp + BitVec.ofNat 64 (8 * i.val)) =
        selectedFieldWord s bit i.val := by
    rw [e.memory]
    exact writeWords_word _ _ _ 12 i.val i.isLt (by decide)
  have w0 : (byteView (selectPrefix s 12).mem).read64 (s.regs.get .rsp + 0#64) =
      (byteView s.mem).read64 (s.regs.get .rsp + 0#64 + if bit then 96#64 else 0#64) := word 0
  have w1 : (byteView (selectPrefix s 12).mem).read64 (s.regs.get .rsp + 8#64) =
      (byteView s.mem).read64 (s.regs.get .rsp + 8#64 + if bit then 96#64 else 0#64) := word 1
  have w2 : (byteView (selectPrefix s 12).mem).read64 (s.regs.get .rsp + 16#64) =
      (byteView s.mem).read64 (s.regs.get .rsp + 16#64 + if bit then 96#64 else 0#64) := word 2
  have w3 : (byteView (selectPrefix s 12).mem).read64 (s.regs.get .rsp + 24#64) =
      (byteView s.mem).read64 (s.regs.get .rsp + 24#64 + if bit then 96#64 else 0#64) := word 3
  have w4 : (byteView (selectPrefix s 12).mem).read64 (s.regs.get .rsp + 32#64) =
      (byteView s.mem).read64 (s.regs.get .rsp + 32#64 + if bit then 96#64 else 0#64) := word 4
  have w5 : (byteView (selectPrefix s 12).mem).read64 (s.regs.get .rsp + 40#64) =
      (byteView s.mem).read64 (s.regs.get .rsp + 40#64 + if bit then 96#64 else 0#64) := word 5
  have w6 : (byteView (selectPrefix s 12).mem).read64 (s.regs.get .rsp + 48#64) =
      (byteView s.mem).read64 (s.regs.get .rsp + 48#64 + if bit then 96#64 else 0#64) := word 6
  have w7 : (byteView (selectPrefix s 12).mem).read64 (s.regs.get .rsp + 56#64) =
      (byteView s.mem).read64 (s.regs.get .rsp + 56#64 + if bit then 96#64 else 0#64) := word 7
  have w8 : (byteView (selectPrefix s 12).mem).read64 (s.regs.get .rsp + 64#64) =
      (byteView s.mem).read64 (s.regs.get .rsp + 64#64 + if bit then 96#64 else 0#64) := word 8
  have w9 : (byteView (selectPrefix s 12).mem).read64 (s.regs.get .rsp + 72#64) =
      (byteView s.mem).read64 (s.regs.get .rsp + 72#64 + if bit then 96#64 else 0#64) := word 9
  have w10 : (byteView (selectPrefix s 12).mem).read64 (s.regs.get .rsp + 80#64) =
      (byteView s.mem).read64 (s.regs.get .rsp + 80#64 + if bit then 96#64 else 0#64) := word 10
  have w11 : (byteView (selectPrefix s 12).mem).read64 (s.regs.get .rsp + 88#64) =
      (byteView s.mem).read64 (s.regs.get .rsp + 88#64 + if bit then 96#64 else 0#64) := word 11
  rw [BitVec.add_zero] at w0
  unfold accumulator alternate PointAdd.X86_64.pointAt
  rw [e.frame .rsp (by decide) (by decide) (by decide)]
  cases bit <;> simp only [Bool.false_eq_true, ↓reduceIte, readLimbs, BitVec.add_assoc, BitVec.add_zero,
    show 32#64 + 8#64 = 40#64 from rfl, show 32#64 + 16#64 = 48#64 from rfl,
    show 32#64 + 24#64 = 56#64 from rfl, show 64#64 + 8#64 = 72#64 from rfl,
    show 64#64 + 16#64 = 80#64 from rfl, show 64#64 + 24#64 = 88#64 from rfl,
    w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11] <;> rfl

theorem select_outside {base : Val} {a : Authority} {s : Cpu} {bit : Bool} (w : Work base a s)
    (e : SelectPrefixView s (selectPrefix s 12) 12 bit) (p : Val) (outside : ¬(firstSlot .double s).Contains p) :
    (selectPrefix s 12).mem.read p = s.mem.read p := by
  have access := read_slot w 568 96 (by decide)
  have delta := caller_outside_delta (firstSlot .double s) access.valid p outside
  have slotBase : (firstSlot .double s).base = s.regs.get .rsp := by
    rw [firstSlot, slot]
    change s.regs.get .rsp - 568#64 + 568#64 = _
    exact BitVec.sub_add_cancel _ _
  rw [slotBase] at delta
  have mem : (byteView (selectPrefix s 12).mem).cells p = (byteView s.mem).cells p := by
    rw [e.memory]
    exact writeWords_outside _ _ _ 12 p delta
  rw [← Crypto.X86_64.byteView_read, ← Crypto.X86_64.byteView_read]
  exact Crypto.ARM64.Imported.read8_of_cell _ mem

end Crypto.Secp256k1.PointMul.X86_64
