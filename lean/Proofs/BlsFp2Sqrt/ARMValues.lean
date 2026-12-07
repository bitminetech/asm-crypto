import Proofs.BlsFp2Sqrt.ARMChildStage

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp2Mul (fieldRegion fieldValue read_field_agree)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp6Mul (toFp fromFp)
open Crypto.BlsFpSqrt (from_toFp fromFp_canonical)
open EthLib.Cryptography.Bls (Fp Fp2)
open EthLib.Base.ByteOrder (ofLE)

def inputFp (s : State) (i : Fin 2) : Fp :=
  toFp (fieldValue s.mem (coefficient s i).base)

def inputPair (s : State) : Fp2 := ⟨inputFp s 0, inputFp s 1⟩

def workValue (origin s : State) (i : Fin 4) : Nat := fieldValue s.mem (slot origin i).base

theorem operand_eq {base : Address} (c : Invocation base) {s : State}
    (ctx : Context base c.cpu s) (i : Fin 2) :
    fieldValue s.mem ((Pointer.input i).address base c.cpu) = fromFp (inputFp c.cpu i) := by
  have same : readWords s.mem (coefficient c.cpu i).base = readWords c.cpu.mem (coefficient c.cpu i).base := by
    apply read_field_agree _ (operand_valid c (.input i))
    exact fun p h => ctx.input p (coefficient_inside c i h)
  have canonical : fieldValue c.cpu.mem (coefficient c.cpu i).base < modulus := by
    fin_cases i
    · change fieldValue c.cpu.mem ((inputArea c.cpu).base + 0#64) < modulus
      rw [BitVec.add_zero]
      exact c.inputCanonical.1
    · exact c.inputCanonical.2
  exact (congrArg BlsFpNeg.Words.value same).trans (from_toFp _ canonical).symm

theorem half_value {base : Address} (c : Invocation base) {s : State}
    (ctx : Context base c.cpu s) :
    fieldValue s.mem (halfArea base).base = fromFp ((Fp.ofNat 2).inverse) := by
  have same := read_field_agree _ c.constantsValid.2.1 (fun p hit => ctx.constants p (.inr (.inl hit)))
  exact (congrArg BlsFpNeg.Words.value same).trans c.halfValue

theorem work_saved {base : Address} (c : Invocation base) {s t : State} {off : Nat}
    {written other : Fin 4} {value : Nat} (update : Updated base c.cpu s t off written value)
    (different : other ≠ written) : workValue c.cpu t other = workValue c.cpu s other := by
  apply congrArg BlsFpNeg.Words.value
  apply read_field_agree _ (slot_valid c other)
  intro p hit
  exact update.unchanged p (fun child => child_slot_disjoint c other p ⟨child, hit⟩)
    (fun store => slots_disjoint c different p ⟨hit, store⟩)

theorem input_of_bytes (s : State) :
    inputPair s = BlsFp6Mul.toFp2 (ofLE (inputValue s).c0, ofLE (inputValue s).c1) := by
  let pair := readFp2 s.mem (inputArea s).base
  unfold inputValue BlsFp2Add.Coefficients.bytes BlsFp6Mul.toFp2
  simp only [BlsFpNeg.ofLE_words]
  have low : inputFp s 0 = toFp pair.c0.value := by
    change toFp (fieldValue s.mem ((inputArea s).base + 0#64)) = _
    rw [BitVec.add_zero]
    rfl
  have high : inputFp s 1 = toFp pair.c1.value := rfl
  unfold inputPair
  rw [low, high]

end Crypto.BlsFp2Sqrt.ARM64
