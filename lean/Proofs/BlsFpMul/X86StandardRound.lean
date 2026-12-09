import Proofs.BlsFpMul.X86StandardCorrection

namespace Crypto.BlsFpMul.X86_64.StandardCall

open X86
open Crypto.BlsFpMul.X86_64
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305 (Word)

open Crypto.Kzg.FrMul (pack pack_append pack_lt correctionLimbs_value)
open Crypto.Kzg.FrMul.X86_64 (inputWord)

private theorem top_shape (s : Cpu) :
    topPlusOne s = accumulatorWords s ++ [s.regs.get .r15] := rfl

private theorem factor_value (s : Cpu) (base : Word)
    (inverse : constantWord s base 48 = BitVec.ofNat 64 negInverse) :
    (s.regs.get .r8 * constantWord s base 48).toNat = correctionWord (pack (topPlusOne s)) := by
  have low : pack (topPlusOne s) % wordRadix = (s.regs.get .r8).toNat := by
    change ((s.regs.get .r8).toNat + wordRadix * pack ((topPlusOne s).drop 1)) % wordRadix = _
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (s.regs.get .r8).isLt]
  have small : negInverse < 2 ^ 64 := by decide +kernel
  rw [inverse, correctionWord, low, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

private theorem top_bound (s : Cpu) (bound : pack (topPlusOne s) < 2 * wordRadix ^ 7) :
    (s.regs.get .r15).toNat < wordRadix - 1 := by
  have length : (accumulatorWords s).length = 7 := rfl
  rw [top_shape, pack_append, length] at bound
  simp only [pack, Nat.mul_zero, Nat.add_zero] at bound
  norm_num [wordRadix] at bound ⊢
  omega

private theorem corrected_value (s : Cpu) (base : Word) (start : Nat) (live : s.ms = none)
    (here : s.rip = base + BitVec.ofNat 64 start) (fits : start + 158 ≤ Standard.x86ModulusOffset)
    (inverse : constantWord s base 48 = BitVec.ofNat 64 negInverse)
    (pool : pack (correctionConstants s base) = Crypto.BlsFpNeg.modulus)
    (bounded : pack (topPlusOne s) < 2 * wordRadix ^ 7) :
    let out := execute (correction start) s
    pack (accumulatorWords out) = (pack (topPlusOne s) + correctionWord (pack (topPlusOne s)) *
      Crypto.BlsFpNeg.modulus) / wordRadix ∧ CorrectionFrame s out base start := by
  let t := execute (correction start) s
  have effects := correction_effect s base start live here fits
  have words : accumulatorWords t = _ := effects.limbs
  have source : modulusRemainder s ++ [s.regs.get .r14, s.regs.get .r15] = topPlusOne s := rfl
  have result := correctionLimbs_value (correctionConstants s base) (modulusRemainder s)
    (s.regs.get .r8 * constantWord s base 48) (s.regs.get .r14) (s.regs.get .r15) rfl (top_bound s bounded)
  rw [source, pool, factor_value s base inverse, Nat.mul_comm Crypto.BlsFpNeg.modulus] at result
  exact ⟨(congrArg pack words).trans result, effects⟩

structure RoundFrame (s out : Cpu) (base : Word) (next : Nat) : Prop where
  memory : out.mem = s.mem
  live : out.ms = none
  pc : out.rip = base + BitVec.ofNat 64 next
  kept : BodyFrame s out

attribute [local irreducible] execute

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6500000 in
theorem round_effect (s : Cpu) (offset base : Word) (width start : Nat) (live : s.ms = none)
    (here : s.rip = base + BitVec.ofNat 64 start) (fits : start + (143 + width) + 158 ≤ Standard.x86ModulusOffset)
    (inverse : constantWord s base 48 = BitVec.ofNat 64 negInverse)
    (pool : pack (correctionConstants s base) = Crypto.BlsFpNeg.modulus)
    (bounded : pack (accumulatorWords s) < radix + Crypto.BlsFpNeg.modulus) :
    let out := execute (round offset width start) s
    pack (accumulatorWords out) = step (pack (fetchedLeft s)) (pack (accumulatorWords s)) (inputWord s .rbx offset).toNat ∧
      RoundFrame s out base (start + (143 + width) + 191) := by
  let accumulated := execute (product offset width) s
  obtain ⟨words, memory, stillLive, kept, pc⟩ := product_effect s offset width live
  have position : accumulated.rip = base + BitVec.ofNat 64 (start + (143 + width)) := by
    rw [pc, here, BitVec.add_assoc, ← BitVec.ofNat_add]
  have packed : pack (topPlusOne accumulated) =
      pack (accumulatorWords s) + pack (fetchedLeft s) * (inputWord s .rbx offset).toNat :=
    (congrArg pack words).trans (productWords_value (fetchedLeft s) (modulusRemainder s) _ _ rfl)
  have left : pack (fetchedLeft s) < radix := pack_lt (fetchedLeft s)
  have right : (inputWord s .rbx offset).toNat < wordRadix := (inputWord s .rbx offset).isLt
  have limit := intermediate_bound _ _ _ left bounded right
  have small : pack (topPlusOne accumulated) < 2 * wordRadix ^ 7 := by
    rw [packed]
    have extent : radix * wordRadix = wordRadix ^ 7 := by decide +kernel
    change pack (accumulatorWords s) + pack (fetchedLeft s) * (inputWord s .rbx offset).toNat +
      correctionWord (pack (accumulatorWords s) + pack (fetchedLeft s) * (inputWord s .rbx offset).toNat) *
        Crypto.BlsFpNeg.modulus < 2 * radix * wordRadix at limit
    rw [Nat.mul_assoc, extent] at limit
    omega
  have same : constantWord accumulated base = constantWord s base := by
    funext off
    simp only [constantWord, show accumulated.mem = s.mem from memory]
  have readyInverse : constantWord accumulated base 48 = BitVec.ofNat 64 negInverse := by rw [same]; exact inverse
  have readyPool : pack (correctionConstants accumulated base) = Crypto.BlsFpNeg.modulus := by
    simpa only [correctionConstants, same] using pool
  obtain ⟨computed, completed⟩ := corrected_value accumulated base (start + (143 + width)) stillLive position fits
    readyInverse readyPool small
  change pack (accumulatorWords (execute (round offset width start) s)) = _ ∧ _
  rw [round, execute_append, Nat.add_assoc start 143 width]
  refine ⟨?_, ⟨completed.memory.trans memory, completed.live, completed.pc,
    fun r allowed => (completed.kept r allowed).trans (kept r allowed)⟩⟩
  rw [computed, packed]
  rfl

end Crypto.BlsFpMul.X86_64.StandardCall
