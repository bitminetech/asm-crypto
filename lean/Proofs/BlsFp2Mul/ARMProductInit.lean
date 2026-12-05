import Proofs.BlsFp2Mul.ARMProductRows

namespace Crypto.BlsFp2Mul.ARM64

open Crypto.ARM64.Imported (runDecoded trace_read_write_reg64)
open Crypto.Poly1305 (Word addWord)
open Crypto.Poly1305.ARM64 (adc adds mul mulHigh addWithCarry64_word)
open Crypto.X25519.Mul.ARM64 (low_product high_product)
open Crypto.Kzg.FrMul (addWords lowProducts highProducts)
open Crypto.Kzg.FrMul.ARM64 (adcs load)
open Crypto.BlsFpMul.ARM64 (pstate_write pstate_after_advance pstate_after_set)

theorem addWord_zero (w : Word) : addWord w (0#64) false = (w, false) := by
  simp [addWord, Crypto.Poly1305.radix, Nat.not_le_of_lt w.isLt]

theorem addWords_zero (xs : List Word) :
    (addWords (List.replicate xs.length 0) xs false).1 = xs := by
  induction xs with
  | nil => rfl
  | cons head tail ih =>
    have zeroHead : addWord 0 head false = (head, false) := by
      simp [addWord, Crypto.Poly1305.radix, Nat.not_le_of_lt head.isLt]
    simp only [List.length_cons, List.replicate_succ, addWords, zeroHead, ih]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 22000000 in
theorem initial_low (s : Arm64.State) :
    let out := runDecoded initializeLow s
    rowWords out 0 6 = lowProducts (multiplicand s) (s.readReg64 .x22) ∧
    out.readReg64 .x22 = s.readReg64 .x22 ∧ ProductFrame s out := by
  refine ⟨?_, ?_, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp (config := {decide := true}) [initializeLow, indices, lane, wideRegisters,
      multiplicand, multiplicandRegister, multiplicandRegisters, rowWords, runDecoded, lowProducts,
      Arm64.execInstWithSvc, Arm64.execDataProc3, Arm64.State.readReg, Arm64.State.writeReg,
      trace_read_write_reg64, mul, low_product, Arm64.Reg.x0, Arm64.Reg.x3, Arm64.Reg.x4,
      Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10,
      Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.x15, Arm64.Reg.x16,
      Arm64.Reg.x17, Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22, Arm64.Reg.x25,
      Arm64.Reg.x26, Arm64.Reg.x27, Arm64.Reg.x28, Arm64.Reg.lr]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 22000000 in
theorem initial_high (s : Arm64.State) :
    let out := runDecoded initializeHigh s
    rowWords out 0 7 = (addWords (rowWords s 0 6 ++ [0])
      (0 :: highProducts (multiplicand s) (s.readReg64 .x22)) false).1 ∧ ProductFrame s out := by
  have result (a b : Word) (carry : Bool) := (addWithCarry64_word a b carry).1
  have cf (a b : Word) (carry : Bool) := (addWithCarry64_word a b carry).2
  have swap (a b : Word) (carry : Bool) : addWord a b carry = addWord b a carry := by
    simp [addWord, Nat.add_comm a.toNat b.toNat]
  have zeroLast (a : Word) (carry : Bool) : addWord (0#64) a carry = addWord a (0#64) carry := swap _ _ _
  refine ⟨?_, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp (config := {decide := true}) [initializeHigh, indices, lane, wideRegisters,
      multiplicand, multiplicandRegister, multiplicandRegisters, rowWords, runDecoded,
      List.flatMap_cons, List.flatMap_nil, addWords, highProducts, addWord_zero, zeroLast,
      Arm64.execInstWithSvc, Arm64.execDataProc3, Arm64.execAddSubShift, Arm64.execAddSubCarry,
      Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg,
      trace_read_write_reg64, pstate_write, pstate_after_advance, pstate_after_set, mulHigh, adds, adcs, adc,
      result, cf, high_product, Arm64.Reg.xzr, Arm64.Reg.x0, Arm64.Reg.x3, Arm64.Reg.x4,
      Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10,
      Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.x15, Arm64.Reg.x16,
      Arm64.Reg.x17, Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22, Arm64.Reg.x23,
      Arm64.Reg.x25, Arm64.Reg.x26, Arm64.Reg.x27, Arm64.Reg.x28, Arm64.Reg.lr]

end Crypto.BlsFp2Mul.ARM64
