import Proofs.BlsFp2Neg.Limbs
import Proofs.BlsFp2Add.ARMEqual
import Proofs.BlsFp12Conjugate.CopyMemory
import Proofs.BlsFp2Add.MemoryFrame

set_option autoImplicit false
namespace Crypto.BlsFp2NegLegacy

open Crypto.Baseline (Region)
open Crypto.X25519.Add (Word)
open Crypto.BlsFpNeg (Words negateWords)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords nthWord)
open Crypto.BlsFp2Add.ARM64 (readCoefficients fieldRegion words_from_read original_words
  high_outside lowOutside)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion copied_word)
open Crypto.HMACSHA256.ARM64 (writeWords_word)

theorem read_copy (m : Arm64.Memory) (dst src : Word) :
    readWords (copyWords m dst src 6) dst = readWords m src := by
  apply words_from_read
  intro i
  rw [copied_word m dst src 6 i.val i.isLt (by decide)]
  fin_cases i <;> simp [nthWord, readWords]

theorem read_written (m : Arm64.Memory) (dst : Word) (w : Words) :
    readWords (writeWords m dst w) dst = w := by
  apply words_from_read
  intro i
  exact writeWords_word _ _ (nthWord w) _ _ i.isLt (by decide)

theorem copy_preserves (m : Arm64.Memory) (dst src p : Word)
    (valid : (copiedRegion dst 6).Valid) (extent : (Region.mk p 48).Valid)
    (away : (copiedRegion dst 6).Disjoint (Region.mk p 48)) :
    readWords (copyWords m dst src 6) p = readWords m p := by
  have h := Crypto.BlsFp2Add.read_words_after_disjoint_writes m (copiedRegion dst 6)
    (Region.mk p 48) (fun i => m.read64 (src + BitVec.ofNat 64 (8 * i))) 6 (Nat.le_refl _)
    valid extent away 0 (Nat.le_refl _)
  simpa only [copiedRegion, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using h

/-- A scalar call sees the staged operand. The stack copy and the call link
may change private memory, while the other coefficient remains readable. -/
structure Phase (before staged after : Arm64.Memory) (tmp src dst other : Word) : Prop where
  input : readWords staged tmp = readWords before src
  preserves : readWords staged other = readWords before other
  result : after = writeWords staged dst (negateWords (readWords staged tmp))

theorem Phase.output {before staged after : Arm64.Memory} {tmp src dst other : Word}
    (h : Phase before staged after tmp src dst other) :
    readWords after dst = negateWords (readWords before src) := by
  rw [h.result, read_written, h.input]

theorem Phase.keeps {before staged after : Arm64.Memory} {tmp src dst other : Word}
    (h : Phase before staged after tmp src dst other)
    (away : ∀ j : Fin 48, 48 ≤ (other + BitVec.ofNat 64 j.val - dst).toNat) :
    readWords after other = readWords before other := by
  rw [h.result, original_words _ _ _ _ away, h.preserves]

theorem two_coefficients {m a b c out : Arm64.Memory} {tmp src dst : Word}
    (destination : (fieldRegion dst).Valid) (source : (fieldRegion src).Valid)
    (overlap : dst = src ∨ (fieldRegion dst).Disjoint (fieldRegion src))
    (low : Phase m a b tmp src dst (src + 48#64))
    (high : Phase b c out tmp (src + 48#64) (dst + 48#64) dst) :
    readCoefficients out dst = BlsFp2Neg.negateCoefficients (readCoefficients m src) := by
  unfold readCoefficients BlsFp2Neg.negateCoefficients
  rw [high.keeps (lowOutside dst), low.output, high.output,
    low.keeps (high_outside dst src destination source overlap)]

theorem reference_result {m a b c out : Arm64.Memory} {tmp src dst : Word}
    (destination : (fieldRegion dst).Valid) (source : (fieldRegion src).Valid)
    (overlap : dst = src ∨ (fieldRegion dst).Disjoint (fieldRegion src))
    (canonical : (readCoefficients m src).canonical)
    (low : Phase m a b tmp src dst (src + 48#64))
    (high : Phase b c out tmp (src + 48#64) (dst + 48#64) dst) :
    (readCoefficients out dst).values = BlsFp2Neg.reference (readCoefficients m src).bytes := by
  rw [two_coefficients destination source overlap low high]
  exact BlsFp2Neg.coefficients_reference _ canonical

#print axioms reference_result
end Crypto.BlsFp2NegLegacy
