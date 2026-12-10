import Proofs.Ed25519Freeze.RISCV64Code
import Proofs.Ed25519Freeze.WordReduction
import Proofs.X25519Add.RISCV64Carry

namespace Crypto.Ed25519.Freeze.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.X25519.Add (Word Words addLimbs)
open Crypto.X25519.Add.RISCV64 (scalar flagValue)
open Crypto.Poly1305 (addWord addWord_result)
open Crypto.Poly1305.RISCV64 (Op execute carry_bit_right)

def outputWords (s : CPU) : Words := ⟨s.reg 13, s.reg 14, s.reg 15, s.reg 16⟩

def offsetWords (s : CPU) : Words := ⟨s.reg 28, s.reg 29, s.reg 30, s.reg 31⟩

private theorem mask_top (w : Word) : (w <<< (1 : Nat)) >>> (1 : Nat) = clearTop w := by
  unfold clearTop
  bv_kernel

private theorem low_mul19 (a : Word) : BitVec.ofNat 64 (a.toNat * 19) = a * 19 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul]

private theorem carry_value (a b : Word) :
    (if (a + b).toNat < b.toNat then 1#64 else 0#64) = flagValue (addWord a b false).2 := by
  simpa [flagValue] using carry_bit_right a b

private theorem carry_other (a b : Word) :
    (if (a + b).toNat < a.toNat then 1#64 else 0#64) = flagValue (addWord a b false).2 := by
  rw [BitVec.add_comm, carry_value]
  congr 1
  simp [addWord, Nat.add_comm a.toNat b.toNat]

private theorem add_with_flag (a b : Word) (c : Bool) :
    (addWord a b c).1 = a + b + flagValue c := by
  simp [addWord_result, flagValue, BitVec.add_assoc]

private theorem addWord_flag (a : Word) (c : Bool) :
    addWord a (flagValue c) false = addWord a 0 c := by
  cases c <;> simp [addWord, flagValue]

private theorem carry_with_flag (a : Word) (c : Bool) :
    (if (a + flagValue c).toNat < (flagValue c).toNat then 1#64 else 0#64) =
      flagValue (addWord a 0 c).2 := by
  simpa only [addWord_flag] using carry_value a (flagValue c)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem fold_effect (s : CPU) (scale : s.reg 6 = 19) :
    outputWords (execute fold s) = foldWords (outputWords s) ∧ (execute fold s).reg 6 = 19 := by
  change s.reg 6#5 = 19 at scale
  simp (config := {decide := true}) [-BitVec.toNat_add, -BitVec.toNat_mul, -BitVec.toNat_ushiftRight,
    fold, outputWords, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, foldWords, topBit,
    mask_top, low_mul19, clearHigh, addSmall, addLimbs, add_with_flag, carry_value,
    addWord_flag, show flagValue false = 0 by rfl, scale]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem addOffset_effect (s : CPU) :
    let out := execute addOffset s
    offsetWords out = addSmall (outputWords s) 19 ∧ outputWords out = outputWords s := by
  simp (config := {decide := true}) [-BitVec.toNat_add,
    addOffset, outputWords, offsetWords, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, addSmall, addLimbs, add_with_flag, carry_other,
    carry_with_flag, show flagValue false = 0 by rfl]

private theorem choose (old candidate : Word) :
    old ^^^ ((old ^^^ candidate) &&& 0xffffffffffffffff#64) = candidate := by
  bv_kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem select_effect (s : CPU) :
    outputWords (execute select s) =
      if topBit (offsetWords s).high = 1 then clearHigh (offsetWords s) else outputWords s := by
  have bitCases : topBit (s.reg 31) = 0 ∨ topBit (s.reg 31) = 1 := by
    have bound := (s.reg 31).isLt
    have fits : (topBit (s.reg 31)).toNat < 2 := by
      simp only [topBit, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      omega
    rcases show (topBit (s.reg 31)).toNat = 0 ∨ (topBit (s.reg 31)).toNat = 1 by omega with h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (BitVec.eq_of_toNat_eq h)
  rcases bitCases with h | h <;>
    change topBit (s.reg 31#5) = _ at h <;>
    simp (config := {decide := true}) [select, selectLimb, outputWords, offsetWords, execute, scalar,
      Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, show ∀ w : Word,
        w >>> (63 : Nat) = topBit w from fun _ => rfl, h, mask_top, clearHigh, choose]

end Crypto.Ed25519.Freeze.RISCV64
