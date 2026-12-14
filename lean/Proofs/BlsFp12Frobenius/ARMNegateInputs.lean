import Proofs.BlsFp12Frobenius.ARMMultiplyInputs

namespace Crypto.BlsFp12Frobenius.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.Poly1305 (Word)
open Crypto.Kzg.FrMul (pack)
open Crypto.BlsFpNeg (Words modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpNeg.ARM64.Standard.Actual (Operands)
open Crypto.BlsFpNeg.ARM64.Standard (entryMoves prefix_effect)
open Crypto.BlsFp6Mul.ARM64 (packed_words)
open Crypto.BlsFp6Neg (fp2Region)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem words_eq_of_value_eq (a b : Words) (values : a.value = b.value) : a = b := by
  rcases a with ⟨a0, a1, a2, a3, a4, a5⟩
  rcases b with ⟨b0, b1, b2, b3, b4, b5⟩
  have a0b := a0.isLt
  have a1b := a1.isLt
  have a2b := a2.isLt
  have a3b := a3.isLt
  have a4b := a4.isLt
  have a5b := a5.isLt
  have b0b := b0.isLt
  have b1b := b1.isLt
  have b2b := b2.isLt
  have b3b := b3.isLt
  have b4b := b4.isLt
  have b5b := b5.isLt
  simp only [Words.value, Crypto.X25519.Add.B, Nat.reducePow] at values
  congr 1 <;> apply BitVec.eq_of_toNat_eq <;> omega

structure NegateReady (base : Word) (initial s : Arm64.State) (i : Fin 6) : Prop where
  pc : s.pc = negateBase base
  dst : s.readReg64 .x1 = scratch initial + 48#64
  src : s.readReg64 .x0 = laneAddr (input initial) i + 48#64
  read : ∀ p, initial.mem.canRead p 1 = true → s.mem.canRead p 1 = true
  write : ∀ p, initial.mem.canWrite p 1 = true → s.mem.canWrite p 1 = true
  modulus : pack (BlsFp2Mul.ARM64.readWords s.mem (negPool base).base 6) = BlsFpNeg.modulus

theorem negate_args {base : Word} (c : Invocation base) {s : Arm64.State} (i : Fin 6)
    (ready : NegateReady base c.cpu s i) : Operands (Crypto.ARM64.Imported.runDecoded entryMoves s) := by
  obtain ⟨dst, src, _, mem, _, _, _⟩ := prefix_effect s
  have pool := negate_pool base s ready.pc
  let sourceLane := fp2Region (laneAddr (input c.cpu) i)
  have sourceFit : sourceLane.Valid := lane_valid c.inputValid i
  have sourceHigh : (slice sourceLane 48 48).Valid :=
    slice_valid sourceLane 48 48 sourceFit (by change 48 + 48 ≤ 96; decide) (by decide)
  have workHigh : (slice (work c.cpu) 48 48).Valid :=
    slice_valid _ _ _ (work_valid c) (by change 48 + 48 ≤ 96; decide) (by decide)
  have sourceBase : (slice sourceLane 48 48).base = s.readReg64 .x0 := ready.src.symm
  have workBase : (slice (work c.cpu) 48 48).base = s.readReg64 .x1 := by
    change (work c.cpu).base + 48#64 = _
    rw [work_base, ready.dst]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro limb
    rw [mem, src, ← sourceBase]
    apply caller_region_read _ _ sourceHigh
    · intro p held
      apply ready.read
      apply c.readInput
      apply lane_inside c.inputValid i p
      exact slice_inside _ _ _ sourceFit (by change 48 + 48 ≤ 96; decide) (by decide) p held
    · change limb.val * 8 + 8 ≤ 48
      have := limb.isLt
      omega
  · intro limb
    rw [mem, pool]
    apply caller_region_read _ _ (c.tablesValid .negPool)
    · exact fun p held => ready.read p (c.readTable .negPool p held)
    · change limb.val * 8 + 8 ≤ 48
      have := limb.isLt
      omega
  · rw [mem, pool]
    apply words_eq_of_value_eq
    change (readWords s.mem (negPool base).base).value = modulusWords.value
    rw [← packed_words, BlsFpNeg.modulusWords_value, ready.modulus]
  · intro limb
    rw [mem, dst, ← workBase]
    apply caller_region_write _ _ workHigh
    · intro p held
      apply ready.write
      apply c.writeStack
      apply work_inside c p
      exact slice_inside _ _ _ (work_valid c) (by change 48 + 48 ≤ 96; decide) (by decide) p held
    · change limb.val * 8 + 8 ≤ 48
      have := limb.isLt
      omega

end Crypto.BlsFp12Frobenius.ARM64
