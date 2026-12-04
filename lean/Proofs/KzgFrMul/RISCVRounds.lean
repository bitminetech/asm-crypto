import Proofs.KzgFrMul.RISCVCorrChain

namespace Crypto.Kzg.FrMul.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add.RISCV64 (scalar)

def digitRead (off : Addr) : Op := scalar (.load .double 31 12 off) 4

def digit (s : CPU) (off : Addr) := s.mem.read64 (s.reg 12 + off)

private theorem execute_append (first rest : List Op) (s : CPU) : execute (first ++ rest) s = execute rest (execute first s) := by
  simp only [execute, List.foldl_append]

private theorem round_shape (off : Addr) : round off = ([digitRead off] ++ productPrefix) ++ correct := by
  have shape : roundBody = productPrefix ++ correct := by rw [← correction_shape, productPrefix, List.take_append_drop]
  simp only [round, shape, digitRead, List.cons_append, List.nil_append]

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

private theorem product_memory (s : CPU) : (execute productPrefix s).mem = s.mem := by
  have shape : productPrefix = productAccumulation ++ upperProduct := by decide +kernel
  rw [shape, execute_append]
  let mid := execute productAccumulation s
  have before := (accumulate_effect s).2.2.1
  change (execute upperProduct mid).mem = s.mem
  exact (upper_effect mid).2.2.2.trans before

private theorem upper_fits (s : CPU) (bound : pack (accumulatorWide s) < 2 * wordRadix ^ 5) :
    (s.reg 18).toNat < wordRadix - 1 := by
  have size : (accumulatorWords s).length = 4 := rfl
  unfold accumulatorWide at bound
  rw [pack_append, size] at bound
  simp only [pack, Nat.mul_zero, Nat.add_zero] at bound
  norm_num [wordRadix] at bound ⊢
  omega

def roundSaved : List Reg := [1, 2, 10, 11, 12, 13, 14, 15, 16, 23]

private theorem frame (s : CPU) (off : Addr) (r : Reg) (kept : r ∈ roundSaved) :
    (execute (round off) s).reg r = s.reg r := by
  let loaded := execute [digitRead off] s
  let product := execute productPrefix loaded
  rw [round_shape, execute_append, execute_append]
  have holds := (digit_effect s off).2.2
  simp only [roundSaved, List.mem_cons, List.not_mem_nil, or_false] at kept
  rcases kept with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact (correction_keeps product _ (by decide)).trans ((product_keeps loaded _ (by decide)).trans (holds _ (by decide)))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7000000 in
theorem round_numeric (s : CPU) (off : Addr) (inverse : constantWord s 32 = BitVec.ofNat 64 negInverse)
    (pool : pack (constantsWords s) = Crypto.Kzg.FrSub.modulus)
    (bounded : pack (shiftedWords s) < radix + Crypto.Kzg.FrSub.modulus) :
    let out := execute (round off) s
    pack (shiftedWords out) = step (pack (inputWords s)) (pack (shiftedWords s)) (digit s off).toNat ∧
      out.mem = s.mem ∧ ∀ r ∈ roundSaved, out.reg r = s.reg r := by
  let loaded := execute [digitRead off] s
  let accumulated := execute productPrefix loaded
  obtain ⟨word, loadedMemory, held⟩ := digit_effect s off
  have heldLoaded (r : Reg) (h : r ≠ 31#5) : loaded.reg r = s.reg r := held r h
  have loadedDigit : loaded.reg 31 = digit s off := word
  have source : inputWords loaded = inputWords s := by
    simp only [inputWords, heldLoaded 13 (by decide), heldLoaded 14 (by decide), heldLoaded 15 (by decide), heldLoaded 16 (by decide)]
  have old : shiftedWords loaded = shiftedWords s := by
    simp only [shiftedWords, accumulatorWords, heldLoaded 5 (by decide), heldLoaded 6 (by decide), heldLoaded 7 (by decide),
      heldLoaded 28 (by decide), heldLoaded 9 (by decide)]
  have product := product_value loaded
  change pack (accumulatorWide accumulated) = pack (inputWords loaded) * (loaded.reg 31).toNat + pack (shiftedWords loaded) at product
  rw [source, old, loadedDigit] at product
  have left : pack (inputWords s) < radix := pack_lt (inputWords s)
  have right : (digit s off).toNat < wordRadix := (digit s off).isLt
  have mul := Nat.mul_lt_mul_of_lt_of_lt left right
  have upper : pack (accumulatorWide accumulated) < 2 * wordRadix ^ 5 := by
    rw [product]
    norm_num [radix, wordRadix, Crypto.Kzg.FrSub.modulus] at bounded mul ⊢
    omega
  have bound := upper_fits accumulated upper
  have sameMem : accumulated.mem = s.mem := (product_memory loaded).trans loadedMemory
  have sameReg : accumulated.reg 23 = s.reg 23 := (product_keeps loaded 23 (by decide)).trans (held 23 (by decide))
  have constant_agree : constantWord accumulated = constantWord s := by
    funext off
    simp only [constantWord, sameMem, sameReg]
  have tableValue : pack (constantsWords accumulated) = Crypto.Kzg.FrSub.modulus := by
    simpa only [constantsWords, constant_agree] using pool
  have invert : constantWord accumulated 32 = BitVec.ofNat 64 negInverse := by
    rw [constant_agree]
    exact inverse
  obtain ⟨correction, finalMem⟩ := correct_numeric accumulated invert tableValue bound
  rw [product] at correction
  have numerical : (pack (inputWords s) * (digit s off).toNat + pack (shiftedWords s) +
        correctionWord (pack (inputWords s) * (digit s off).toNat + pack (shiftedWords s)) * Crypto.Kzg.FrSub.modulus) / wordRadix =
      step (pack (inputWords s)) (pack (shiftedWords s)) (digit s off).toNat := by
    unfold step
    rw [Nat.add_comm (pack (inputWords s) * (digit s off).toNat) (pack (shiftedWords s))]
  change pack (shiftedWords (execute (round off) s)) = _ ∧ (execute (round off) s).mem = _ ∧ _
  have compute : execute (round off) s = execute correct accumulated := by
    simp only [round_shape, execute_append, loaded, accumulated]
  refine ⟨?_, ?_, frame s off⟩
  · rw [compute]
    exact correction.trans numerical
  · rw [compute]
    exact finalMem.trans sameMem

end Crypto.Kzg.FrMul.RISCV64
