import Proofs.BlsFpMul.RISCVCorrection

namespace Crypto.BlsFpMul.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add.RISCV64 (scalar)
open Crypto.Kzg.FrMul (pack pack_append pack_lt)

def digitRead (off : Addr) : Op := scalar (.load .double 31 12 off) 4

def digit (s : CPU) (off : Addr) := s.mem.read64 (s.reg 12 + off)

private theorem round_shape (off : Addr) : round off = ([digitRead off] ++ product) ++ reduction := by rfl

private theorem digit_effect (s : CPU) (off : Addr) :
    let out := execute [digitRead off] s
    out.reg 31 = digit s off ∧ out.mem = s.mem ∧
      ∀ r : Reg, r ≠ 31#5 → out.reg r = s.reg r := by
  refine ⟨?_, rfl, ?_⟩
  · simp (config := {decide := true}) [digitRead, digit, execute, scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.Width.load, Crypto.RISCV64.reg_put]
  · intro r kept
    by_cases zero : r = 0#5
    · subst r
      exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · simp (config := {decide := true}) [digitRead, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put, kept, zero]

private theorem upper_fits (s : CPU) (bound : pack (accumulatorWide s) < 2 * wordRadix ^ 7) :
    (s.reg 18).toNat < wordRadix - 1 := by
  have size : (accumulatorWords s).length = 6 := rfl
  unfold accumulatorWide at bound
  rw [pack_append, size] at bound
  simp only [pack, Nat.mul_zero, Nat.add_zero] at bound
  norm_num [wordRadix] at bound ⊢
  omega

def roundSaved : List Reg := [1, 2, 8, 10, 11, 12, 13, 14, 15, 16, 17, 23]

private theorem frame (s : CPU) (off : Addr) (r : Reg) (kept : r ∈ roundSaved) :
    (execute (round off) s).reg r = s.reg r := by
  let loaded := execute [digitRead off] s
  let multiplied := execute product loaded
  rw [round_shape, execute_append, execute_append]
  have holds := (digit_effect s off).2.2
  simp only [roundSaved, List.mem_cons, List.not_mem_nil, or_false] at kept
  rcases kept with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact (correction_keeps multiplied _ (by decide)).trans ((product_keeps loaded _ (by decide)).trans (holds _ (by decide)))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7000000 in
theorem round_numeric (s : CPU) (off : Addr) (inverse : constantWord s 48 = BitVec.ofNat 64 negInverse)
    (pool : pack (constantsWords s) = Crypto.BlsFpNeg.modulus)
    (bounded : pack (shiftedWords s) < radix + Crypto.BlsFpNeg.modulus) :
    let out := execute (round off) s
    pack (shiftedWords out) = step (pack (inputWords s)) (pack (shiftedWords s)) (digit s off).toNat ∧
      out.mem = s.mem ∧ ∀ r ∈ roundSaved, out.reg r = s.reg r := by
  let loaded := execute [digitRead off] s
  let accumulated := execute product loaded
  obtain ⟨word, loadedMemory, held⟩ := digit_effect s off
  have heldLoaded (r : Reg) (h : r ≠ 31#5) : loaded.reg r = s.reg r := held r h
  have loadedDigit : loaded.reg 31 = digit s off := word
  have source : inputWords loaded = inputWords s := by
    simp only [inputWords, heldLoaded 13 (by decide), heldLoaded 14 (by decide), heldLoaded 15 (by decide), heldLoaded 16 (by decide), heldLoaded 17 (by decide), heldLoaded 8 (by decide)]
  have old : shiftedWords loaded = shiftedWords s := by
    simp only [shiftedWords, accumulatorWords, heldLoaded 5 (by decide), heldLoaded 6 (by decide), heldLoaded 7 (by decide),
      heldLoaded 28 (by decide), heldLoaded 29 (by decide), heldLoaded 30 (by decide), heldLoaded 9 (by decide)]
  have beforeMemory := (product_effect loaded).2
  have shape := (product_effect loaded).1
  have actual : pack (accumulatorWide accumulated) =
      pack (shiftedWords s) + pack (inputWords s) * (digit s off).toNat := by
    rw [shape, productWords_value (inputWords loaded) (accumulatorWords loaded) (loaded.reg 31) (loaded.reg 9) (by rfl), ← shiftedWords, source, old, loadedDigit]
  have left : pack (inputWords s) < radix := pack_lt (inputWords s)
  have right : (digit s off).toNat < wordRadix := (digit s off).isLt
  have limit := intermediate_bound _ _ _ left bounded right
  have upper : pack (accumulatorWide accumulated) < 2 * wordRadix ^ 7 := by
    rw [actual]
    have extent : radix * wordRadix = wordRadix ^ 7 := by decide +kernel
    change pack (shiftedWords s) + pack (inputWords s) * (digit s off).toNat +
      correctionWord (pack (shiftedWords s) + pack (inputWords s) * (digit s off).toNat) *
        Crypto.BlsFpNeg.modulus < 2 * radix * wordRadix at limit
    rw [Nat.mul_assoc, extent] at limit
    omega
  have bound := upper_fits accumulated upper
  have sameMem : accumulated.mem = s.mem := beforeMemory.trans loadedMemory
  have sameReg : accumulated.reg 23 = s.reg 23 := (product_keeps loaded 23 (by decide)).trans (held 23 (by decide))
  have constant_agree : constantWord accumulated = constantWord s := by
    funext off
    simp only [constantWord, sameMem, sameReg]
  have tableValue : pack (constantsWords accumulated) = Crypto.BlsFpNeg.modulus := by
    simpa only [constantsWords, constant_agree] using pool
  have invert : constantWord accumulated 48 = BitVec.ofNat 64 negInverse := by
    rw [constant_agree]
    exact inverse
  obtain ⟨correction, finalMem⟩ := correct_numeric accumulated invert tableValue bound
  rw [actual] at correction
  change pack (shiftedWords (execute (round off) s)) = _ ∧ (execute (round off) s).mem = _ ∧ _
  have compute : execute (round off) s = execute reduction accumulated := by
    simp only [round_shape, execute_append, loaded, accumulated]
  refine ⟨?_, ?_, frame s off⟩
  · rw [compute]
    exact correction
  · rw [compute]
    exact finalMem.trans sameMem

end Crypto.BlsFpMul.RISCV64
