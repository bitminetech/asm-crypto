import Proofs.BlsPsi.ARMNegEntry
import Proofs.BlsFp2Mul.ScalarMemory

namespace Crypto.BlsPsi.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpNeg (Words ofLE_words neg_mask_eq_reference)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords nthWord fieldRegion)
open Crypto.BlsFp2Mul (read_field_written read_field_agree)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion copied_outside)
open Crypto.BlsPsi2 (readCoordinate coefficientNeg)

theorem copy_fields (m : Arm64.Memory) (result input : Address) :
    copyWords m result input 6 = writeWords m result (readWords m input) := by
  have copyPrefix (n : Nat) (limit : n ≤ 6) :
      copyWords m result input n =
      Crypto.HMACSHA256.ARM64.writeWords m result (nthWord (readWords m input)) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [copyWords,Crypto.HMACSHA256.ARM64.writeWords]
      have prev := ih (by omega)
      unfold copyWords at prev
      rw [prev]
      congr 1
      have small : n < 6 := limit
      interval_cases n <;> simp [nthWord,readWords]
  exact copyPrefix 6 (by decide)

theorem imaginary_kept {y : Bool} {s : State} (access : RealCopyAccess y s)
    (imaginary : (fieldRegion (s.sp+coordinateOffset y+48#64)).Valid)
    (apart : (fieldRegion (s.sp+coordinateOffset y+48#64)).Disjoint (copiedRegion (s.sp+192#64) 6)) :
    readWords (realCopied y s).mem (s.sp+coordinateOffset y+48#64) =
      readWords s.mem (s.sp+coordinateOffset y+48#64) := by
  rw [(real_effect access).mem]
  exact read_field_agree _ imaginary (fun p included =>
    copied_outside _ _ _ _ access.output p (fun h => apart p ⟨included,h⟩))

theorem real_copy_value {y : Bool} {s : State} (access : RealCopyAccess y s) :
    readWords (realCopied y s).mem (s.sp+192#64) = readWords s.mem (s.sp+coordinateOffset y) := by
  rw [(real_effect access).mem,copy_fields,read_field_written]

theorem neg_value {base : Address} {s : State} (ready : NegEntry base s) :
    (readWords (negated s).mem (s.readReg64 .x0)).value = coefficientNeg ((readWords s.mem (s.readReg64 .x1)).value) := by
  have native := (neg_effect ready).value
  unfold BlsFpNeg.Result at native
  rw [← neg_mask_eq_reference _ (by simpa only [BlsFpNeg.Valid,ofLE_words] using ready.inputValid),
    ofLE_words,ofLE_words] at native
  rw [(neg_effect ready).memory,read_field_written]
  exact native

theorem coefficient_value (m : Arm64.Memory) (a : Address) :
    readCoordinate m a = ((readWords m a).value,(readWords m (a+48#64)).value) := rfl

theorem negate_preserves_real {base : Address} {s : State} (ready : NegEntry base s) {p : Address}
    (written : (fieldRegion (s.readReg64 .x0)).Valid) (kept : (fieldRegion p).Valid)
    (separate : (fieldRegion p).Disjoint (fieldRegion (s.readReg64 .x0))) :
    readWords (negated s).mem p = readWords s.mem p := by
  rw [(neg_effect ready).memory]
  apply read_field_agree _ kept
  intro a h
  apply Crypto.HMACSHA256.ARM64.writeWords_outside
  exact caller_outside_delta _ written a (fun hit => separate a ⟨h,hit⟩)

end Crypto.BlsPsi.ARM64
