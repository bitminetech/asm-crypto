import Proofs.Secp256k1PointMul.RISCVSelectLoop

namespace Crypto.Secp256k1.PointMul.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

set_option maxRecDepth 15000

def pointSlot (s : CPU) (off : Nat) : Region := regionSlice (workspace s) (592 + off) 96

theorem pointSlot_base (s : CPU) (off : Nat) :
    (pointSlot s off).base = s.reg 2#5 + BitVec.ofNat 64 off := by
  have sp : (workspace s).base = s.reg 2#5 - 592#64 := by
    change s.reg 2#5 + 288#64 - 880#64 = _
    bv_omega
  change (workspace s).base + BitVec.ofNat 64 (592 + off) = _
  rw [sp, BitVec.ofNat_add, ← BitVec.add_assoc]
  simp only [BitVec.sub_add_cancel]

theorem select_coordinates {s : CPU} {bit : Bool} (e : SelectPrefixView s (selectPrefix s 12) 12 bit) :
    accumulator (selectPrefix s 12) = if bit then alternate s else accumulator s := by
  have word (i : Fin 12) :
      (selectPrefix s 12).mem.read64 (s.reg 2#5 + cursorAt i.val) = selectedFieldWord s bit i.val := by
    rw [e.memory, cursorAt]
    exact writeWords_word _ _ _ 12 i.val i.isLt (by decide)
  have w0 : (selectPrefix s 12).mem.read64 (s.reg 2#5 + 0#64) =
      s.mem.read64 (s.reg 2#5 + 0#64 + if bit then 96#64 else 0#64) := word 0
  have w1 : (selectPrefix s 12).mem.read64 (s.reg 2#5 + 8#64) =
      s.mem.read64 (s.reg 2#5 + 8#64 + if bit then 96#64 else 0#64) := word 1
  have w2 : (selectPrefix s 12).mem.read64 (s.reg 2#5 + 16#64) =
      s.mem.read64 (s.reg 2#5 + 16#64 + if bit then 96#64 else 0#64) := word 2
  have w3 : (selectPrefix s 12).mem.read64 (s.reg 2#5 + 24#64) =
      s.mem.read64 (s.reg 2#5 + 24#64 + if bit then 96#64 else 0#64) := word 3
  have w4 : (selectPrefix s 12).mem.read64 (s.reg 2#5 + 32#64) =
      s.mem.read64 (s.reg 2#5 + 32#64 + if bit then 96#64 else 0#64) := word 4
  have w5 : (selectPrefix s 12).mem.read64 (s.reg 2#5 + 40#64) =
      s.mem.read64 (s.reg 2#5 + 40#64 + if bit then 96#64 else 0#64) := word 5
  have w6 : (selectPrefix s 12).mem.read64 (s.reg 2#5 + 48#64) =
      s.mem.read64 (s.reg 2#5 + 48#64 + if bit then 96#64 else 0#64) := word 6
  have w7 : (selectPrefix s 12).mem.read64 (s.reg 2#5 + 56#64) =
      s.mem.read64 (s.reg 2#5 + 56#64 + if bit then 96#64 else 0#64) := word 7
  have w8 : (selectPrefix s 12).mem.read64 (s.reg 2#5 + 64#64) =
      s.mem.read64 (s.reg 2#5 + 64#64 + if bit then 96#64 else 0#64) := word 8
  have w9 : (selectPrefix s 12).mem.read64 (s.reg 2#5 + 72#64) =
      s.mem.read64 (s.reg 2#5 + 72#64 + if bit then 96#64 else 0#64) := word 9
  have w10 : (selectPrefix s 12).mem.read64 (s.reg 2#5 + 80#64) =
      s.mem.read64 (s.reg 2#5 + 80#64 + if bit then 96#64 else 0#64) := word 10
  have w11 : (selectPrefix s 12).mem.read64 (s.reg 2#5 + 88#64) =
      s.mem.read64 (s.reg 2#5 + 88#64 + if bit then 96#64 else 0#64) := word 11
  rw [BitVec.add_zero] at w0
  unfold accumulator alternate PointAdd.RISCV64.pointAt
  rw [e.frame.stack]
  cases bit <;> simp only [Bool.false_eq_true, ↓reduceIte, readLimbs,
    Crypto.P256.ModAdd.RISCV64.wordAt, BitVec.add_assoc, BitVec.add_zero,
    show 32#64 + 8#64 = 40#64 from rfl, show 32#64 + 16#64 = 48#64 from rfl,
    show 32#64 + 24#64 = 56#64 from rfl, show 64#64 + 8#64 = 72#64 from rfl,
    show 64#64 + 16#64 = 80#64 from rfl, show 64#64 + 24#64 = 88#64 from rfl,
    w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11] <;> rfl

theorem select_outside {base : Addr} {s : CPU} {bit : Bool} (w : Work base s)
    (e : SelectPrefixView s (selectPrefix s 12) 12 bit) (p : Addr) (outside : ¬(pointSlot s 0).Contains p) :
    (selectPrefix s 12).mem.cells p = s.mem.cells p := by
  have access := read_slot w 592 96 (by decide)
  have delta := caller_outside_delta (pointSlot s 0) access.valid p outside
  rw [pointSlot_base, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at delta
  rw [e.memory]
  exact writeWords_outside _ _ _ 12 p delta

end Crypto.Secp256k1.PointMul.RISCV64
