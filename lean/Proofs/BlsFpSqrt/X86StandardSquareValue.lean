import Proofs.BlsFpSqrt.X86StandardSquareRun
import Proofs.BlsFpPow.Storage
namespace Crypto.BlsFpSqrt.X86_64.Standard
set_option maxRecDepth 16000
open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice_valid regionSlices_disjoint)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFp6Mul (toFp fromFp)
open EthLib.Cryptography.Bls (Fp)

def squareValue (s : Cpu) :=
  let root := Fp.powNat (toFp (inputValue s)) Crypto.BlsFpSqrt.exponent
  fromFp (root * root)

theorem candidate_before {fast : Bool} {base : Val} {c : Invocation fast base} {s : Cpu} (p : Powered c s) :
    readLimbs (squareEntry fast base s).mem (candidateArea c.cpu).base = readLimbs s.mem (candidateArea c.cpu).base := by
  refine limbs_kept _ _ _ (regionSlice_valid _ _ _ c.frame_valid (by change 944 + 48 ≤ 1096; decide))
    (by change 48 ≤ 48; decide) ?_
  intro x within
  exact square_entry_unchanged p x (fun writes =>
    regionSlices_disjoint (frame c.cpu) 936 8 944 48 c.frame_valid
      (by decide) (by change 944 + 48 ≤ 1096; decide) x ⟨writes, within⟩)

theorem square_value {base : Val} {c : Invocation false base} {s out : Cpu} {answer : Crypto.BlsFpNeg.Words}
    (p : Powered c s) (code : Crypto.BlsFpMul.X86_64.StandardCall.loaded (multiplyAt false base) (squareEntry false base s))
    (result : Crypto.BlsFpMul.X86_64.StandardCall.NativeResult (squareEntry false base s) out answer) :
    answer.value = squareValue c.cpu := by
  let inv := squareInvocation p code
  have computed := result.value
  have left := inv.leftWord
  have right := inv.rightWord
  unfold Crypto.BlsFpMul.X86_64.StandardCall.leftRegion at left
  unfold Crypto.BlsFpMul.X86_64.StandardCall.rightRegion at right
  dsimp only [inv, squareInvocation] at left right
  rw [left, right, Crypto.BlsFpMul.X86_64.StandardCall.pack_words, Crypto.BlsFpMul.X86_64.StandardCall.pack_words] at computed
  change answer.value = Crypto.BlsFpMul.referenceValue
    (readLimbs (squareEntry false base s).mem (Crypto.BlsFpMul.X86_64.StandardCall.leftRegion (squareEntry false base s)).base).value
    (readLimbs (squareEntry false base s).mem (Crypto.BlsFpMul.X86_64.StandardCall.rightRegion (squareEntry false base s)).base).value at computed
  rw [square_left p, square_right p, candidate_before p, p.value] at computed
  rw [computed]
  exact (Crypto.BlsFpPow.encoded_product _ _).symm
theorem square_adx_value {base : Val} {c : Invocation true base} {s out : Cpu} {answer : Crypto.BlsFpNeg.Words}
    (p : Powered c s) (code : Crypto.BlsFpMul.X86_64.ADX.loaded (multiplyAt true base) (squareEntry true base s))
    (result : Crypto.BlsFpMul.X86_64.ADX.NativeResult (squareEntry true base s) out answer) :
    answer.value = squareValue c.cpu := by
  let inv := squareADXInvocation p code
  have computed := result.value
  have left := inv.leftWord
  have right := inv.rightWord
  unfold Crypto.BlsFpMul.X86_64.ADX.leftRegion at left
  unfold Crypto.BlsFpMul.X86_64.ADX.rightRegion at right
  dsimp only [inv, squareADXInvocation] at left right
  rw [left, right, Crypto.BlsFpMul.X86_64.ADX.pack_words, Crypto.BlsFpMul.X86_64.ADX.pack_words] at computed
  change answer.value = Crypto.BlsFpMul.referenceValue
    (readLimbs (squareEntry true base s).mem (Crypto.BlsFpMul.X86_64.ADX.leftRegion (squareEntry true base s)).base).value
    (readLimbs (squareEntry true base s).mem (Crypto.BlsFpMul.X86_64.ADX.rightRegion (squareEntry true base s)).base).value at computed
  rw [adx_square_left p, adx_square_right p, candidate_before p, p.value] at computed
  rw [computed]
  exact (Crypto.BlsFpPow.encoded_product _ _).symm
end Crypto.BlsFpSqrt.X86_64.Standard
