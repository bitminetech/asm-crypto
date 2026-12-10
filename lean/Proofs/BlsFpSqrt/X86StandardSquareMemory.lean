import Proofs.BlsFpSqrt.X86StandardSquareValue
import Proofs.BlsFpPow.X86StandardProduct
import Proofs.BlsFpPow.X86ADXProduct
namespace Crypto.BlsFpSqrt.X86_64.Standard
set_option maxRecDepth 16000
open X86 Crypto.Baseline
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (nthWord)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open Crypto.X86_64 (byteView_read64)
open Crypto.BlsFpMul.X86_64 (readLimbs)

theorem square_limbs {s out : Cpu} {answer : Words}
    (result : Crypto.BlsFpMul.X86_64.StandardCall.NativeResult s out answer) :
    readLimbs out.mem (Crypto.BlsFpMul.X86_64.StandardCall.resultRegion s).base = answer := by
  have word (i : Fin 6) : out.mem.readSize .q ((Crypto.BlsFpMul.X86_64.StandardCall.resultRegion s).base +
      BitVec.ofNat 64 (8 * i.val)) = nthWord answer i.val := by
    rw [byteView_read64, result.memory]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  have a := word 0
  have b := word 1
  have d := word 2
  have e := word 3
  have f := word 4
  have g := word 5
  cases answer
  simp [readLimbs, nthWord] at a b d e f g ⊢
  exact ⟨a, b, d, e, f, g⟩

theorem square_frame_memory {s out : Cpu} {answer : Words}
    (scratch : (Crypto.BlsFpMul.X86_64.StandardCall.scratchRegion s).Valid)
    (destination : (Crypto.BlsFpMul.X86_64.StandardCall.resultRegion s).Valid)
    (done : Crypto.BlsFpMul.X86_64.StandardCall.NativeResult s out answer) :
    ∀ p, ¬(Crypto.BlsFpMul.X86_64.StandardCall.scratchRegion s).Contains p →
      ¬(Crypto.BlsFpMul.X86_64.StandardCall.resultRegion s).Contains p → out.mem.read p = s.mem.read p := by
  intro p outsideStack outsideResult
  have pastStack := Crypto.ARM64.Imported.caller_outside_delta _ scratch p outsideStack
  have pastResult := Crypto.ARM64.Imported.caller_outside_delta _ destination p outsideResult
  have same : (Crypto.X86_64.byteView out.mem).cells p = (Crypto.X86_64.byteView s.mem).cells p := by
    rw [done.memory]
    exact (Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ _ _ pastResult).trans
      (Crypto.BlsFpMul.X86_64.StandardCall.pushed_byte s p pastStack)
  simpa only [Crypto.X86_64.byteView_read] using Crypto.ARM64.Imported.read8_of_cell p same

theorem square_adx_limbs {s out : Cpu} {answer : Words}
    (result : Crypto.BlsFpMul.X86_64.ADX.NativeResult s out answer) :
    readLimbs out.mem (Crypto.BlsFpMul.X86_64.ADX.resultRegion s).base = answer := by
  have word (i : Fin 6) : out.mem.readSize .q ((Crypto.BlsFpMul.X86_64.ADX.resultRegion s).base +
      BitVec.ofNat 64 (8 * i.val)) = nthWord answer i.val := by
    rw [byteView_read64, result.memory]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  have a := word 0
  have b := word 1
  have d := word 2
  have e := word 3
  have f := word 4
  have g := word 5
  cases answer
  simp [readLimbs, nthWord] at a b d e f g ⊢
  exact ⟨a, b, d, e, f, g⟩

theorem square_adx_frame_memory {s out : Cpu} {answer : Words}
    (scratch : (Crypto.BlsFpMul.X86_64.ADX.scratchRegion s).Valid)
    (destination : (Crypto.BlsFpMul.X86_64.ADX.resultRegion s).Valid)
    (done : Crypto.BlsFpMul.X86_64.ADX.NativeResult s out answer) :
    ∀ p, ¬(Crypto.BlsFpMul.X86_64.ADX.scratchRegion s).Contains p →
      ¬(Crypto.BlsFpMul.X86_64.ADX.resultRegion s).Contains p → out.mem.read p = s.mem.read p := by
  intro p outsideStack outsideResult
  have pastStack := Crypto.ARM64.Imported.caller_outside_delta _ scratch p outsideStack
  have pastResult := Crypto.ARM64.Imported.caller_outside_delta _ destination p outsideResult
  have same : (Crypto.X86_64.byteView out.mem).cells p = (Crypto.X86_64.byteView s.mem).cells p := by
    rw [done.memory]
    exact (Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ _ _ pastResult).trans
      (Crypto.BlsFpMul.X86_64.ADX.pushed_byte s p pastStack)
  simpa only [Crypto.X86_64.byteView_read] using Crypto.ARM64.Imported.read8_of_cell p same

end Crypto.BlsFpSqrt.X86_64.Standard
