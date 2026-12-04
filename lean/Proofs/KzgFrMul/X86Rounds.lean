import Proofs.KzgFrMul.X86CorrChain

namespace Crypto.Kzg.FrMul.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305 (Word)

def inputWords (s : Cpu) : List Word :=
  [inputWord s .rsi 0, inputWord s .rsi 8, inputWord s .rsi 16, inputWord s .rsi 24]

def round (offset : Word) (width start : Nat) : List Instr :=
  productCode offset width ++ correctionCode (start + (95 + width))

private theorem execute_append (first rest : List Instr) (s : Cpu) :
    execute (first ++ rest) s = execute rest (execute first s) := by
  simp only [execute, List.foldl_append]

private theorem factor_value (s : Cpu) (base : Word)
    (inverse : constantWord s base 32 = BitVec.ofNat 64 negInverse) :
    (s.regs.get .r8 * constantWord s base 32).toNat = correctionWord (pack (topPlusOne s)) := by
  have low : pack (topPlusOne s) % wordRadix = (s.regs.get .r8).toNat := by
    change ((s.regs.get .r8).toNat + wordRadix * pack ((topPlusOne s).drop 1)) % wordRadix = _
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (s.regs.get .r8).isLt]
  have small : negInverse < 2 ^ 64 := by decide +kernel
  rw [inverse, correctionWord, low, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

private theorem top_bound (s : Cpu) (bound : pack (topPlusOne s) < 2 * wordRadix ^ 5) :
    (s.regs.get .r13).toNat < wordRadix - 1 := by
  have length : (limbWords s).length = 5 := rfl
  unfold topPlusOne at bound
  rw [pack_append, length] at bound
  simp only [pack, Nat.mul_zero, Nat.add_zero] at bound
  norm_num [wordRadix] at bound ⊢
  omega

private theorem corrected_value (s : Cpu) (base : Word) (start : Nat) (live : s.ms = none)
    (here : s.rip = base + BitVec.ofNat 64 start) (fits : start + 98 ≤ x86ModulusOffset)
    (inverse : constantWord s base 32 = BitVec.ofNat 64 negInverse)
    (pool : pack (correctionConstants s base) = Crypto.Kzg.FrSub.modulus)
    (bounded : pack (topPlusOne s) < 2 * wordRadix ^ 5) :
    let out := execute (correctionCode start) s
    pack (limbWords out) = (pack (topPlusOne s) + correctionWord (pack (topPlusOne s)) *
      Crypto.Kzg.FrSub.modulus) / wordRadix ∧ CorrectionFrame s out base start := by
  let t := execute (correctionCode start) s
  have effects := correction_effect s base start live here fits
  have words : limbWords t = _ := effects.limbs
  have source : lowWords s ++ [s.regs.get .r12, s.regs.get .r13] = topPlusOne s := rfl
  have result := correctionLimbs_value (correctionConstants s base) (lowWords s)
    (s.regs.get .r8 * constantWord s base 32) (s.regs.get .r12) (s.regs.get .r13) rfl (top_bound s bounded)
  rw [source, pool, factor_value s base inverse, Nat.mul_comm Crypto.Kzg.FrSub.modulus] at result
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
    (here : s.rip = base + BitVec.ofNat 64 start) (fits : start + (95 + width) + 98 ≤ x86ModulusOffset)
    (inverse : constantWord s base 32 = BitVec.ofNat 64 negInverse)
    (pool : pack (correctionConstants s base) = Crypto.Kzg.FrSub.modulus)
    (bounded : pack (limbWords s) < radix + Crypto.Kzg.FrSub.modulus) :
    let out := execute (round offset width start) s
    pack (limbWords out) = step (pack (inputWords s)) (pack (limbWords s)) (inputWord s .rbx offset).toNat ∧
      RoundFrame s out base (start + (95 + width) + 131) := by
  let accumulated := execute (productCode offset width) s
  obtain ⟨words, memory, stillLive, kept⟩ := product_effect s offset width live
  have position : accumulated.rip = base + BitVec.ofNat 64 (start + (95 + width)) := by
    rw [product_pc s offset width live, here, BitVec.add_assoc, ← BitVec.ofNat_add]
  have packed : pack (topPlusOne accumulated) = pack (inputWords s) * (inputWord s .rbx offset).toNat + pack (limbWords s) :=
    (congrArg pack words).trans (productWords_value ..)
  have left : pack (inputWords s) < radix := pack_lt (inputWords s)
  have right : (inputWord s .rbx offset).toNat < wordRadix := (inputWord s .rbx offset).isLt
  have prod := Nat.mul_lt_mul_of_lt_of_lt left right
  have small : pack (topPlusOne accumulated) < 2 * wordRadix ^ 5 := by
    rw [packed]
    norm_num [wordRadix, radix, Crypto.Kzg.FrSub.modulus] at bounded prod ⊢
    omega
  have same : constantWord accumulated base = constantWord s base := by
    funext off
    simp only [constantWord, show accumulated.mem = s.mem from memory]
  have readyInverse : constantWord accumulated base 32 = BitVec.ofNat 64 negInverse := by rw [same]; exact inverse
  have readyPool : pack (correctionConstants accumulated base) = Crypto.Kzg.FrSub.modulus := by
    simpa only [correctionConstants, same] using pool
  obtain ⟨computed, completed⟩ := corrected_value accumulated base (start + (95 + width)) stillLive position fits
    readyInverse readyPool small
  change pack (limbWords (execute (round offset width start) s)) = _ ∧ _
  rw [round, execute_append]
  refine ⟨?_, ⟨completed.memory.trans memory, completed.live, completed.pc,
    fun r allowed => (completed.kept r allowed).trans (kept r allowed)⟩⟩
  rw [computed, packed]
  unfold step
  rw [Nat.add_comm (pack (inputWords s) * (inputWord s .rbx offset).toNat) (pack (limbWords s))]

end Crypto.Kzg.FrMul.X86_64
