import Proofs.BlsG1Double.MemoryPlan
import Proofs.BlsG1Double.Curve

set_option autoImplicit false

namespace Crypto.BlsG1Double

open Crypto.Poly1305 (Word)
open Crypto.BlsFpNeg (modulus ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Mul (fieldValue)
open EthLib.Base.ByteOrder (ofLE)
open Crypto.BlsFp6Mul (fromFp)

def readPoint (m : Arm64.Memory) (p : Word) : Crypto.BlsG1Neg.Point :=
  ⟨(readWords m p).bytes, (readWords m (p + 48#64)).bytes, (readWords m (p + 96#64)).bytes⟩

def pointValue (m : Arm64.Memory) (p : Word) : Nat × Nat × Nat :=
  (fieldValue m p, fieldValue m (p + 48#64), fieldValue m (p + 96#64))

theorem point_value (m : Arm64.Memory) (p : Word) :
    pointValue m p = (ofLE (readPoint m p).x, ofLE (readPoint m p).y, ofLE (readPoint m p).z) := by
  simp only [readPoint, pointValue, fieldValue, ofLE_words]

theorem input_canonical (l : Layout) (m : Arm64.Memory) (canonical : ∀ i, inputValue l m i < modulus) :
    Crypto.BlsG1Neg.Valid (readPoint m l.source) := by
  have a := canonical 0
  have b := canonical 1
  have c := canonical 2
  change fieldValue m (l.source + 0#64) < modulus at a
  rw [BitVec.add_zero] at a
  change fieldValue m (l.source + 48#64) < modulus at b
  change fieldValue m (l.source + 96#64) < modulus at c
  simp only [Crypto.BlsG1Neg.Valid, Crypto.BlsFpNeg.Valid, readPoint, ofLE_words]
  exact ⟨a, b, c⟩

theorem native_inputs (l : Layout) (m : Arm64.Memory) (canonical : ∀ i, inputValue l m i < modulus) :
    fromFp ∘ pointInput (decode (readPoint m l.source)) = inputValue l m := by
  funext i
  have same := decode_coordinates (readPoint m l.source) (input_canonical l m canonical)
  fin_cases i
  · have x := congrArg Prod.fst same
    simpa [coordinates, pointInput, Function.comp_def, readPoint, ofLE_words,
      inputValue, inputSlot, pointRegion, BlsFp12Conjugate.slice, fieldValue] using x
  · have y := congrArg (fun p : Nat × Nat × Nat => p.2.1) same
    simpa [coordinates, pointInput, Function.comp_def, readPoint, ofLE_words,
      inputValue, inputSlot, pointRegion, BlsFp12Conjugate.slice, fieldValue] using y
  · have z := congrArg (fun p : Nat × Nat × Nat => p.2.2) same
    simpa [coordinates, pointInput, Function.comp_def, readPoint, ofLE_words,
      inputValue, inputSlot, pointRegion, BlsFp12Conjugate.slice, fieldValue] using z

theorem has_output (l : Layout) (m : Arm64.Memory) (canonical : ∀ i, inputValue l m i < modulus) :
    ∃ result, runPlan Operation.residue (inputValue l m) (fun _ => none) stages = some result ∧
      output result = some (coordinates (arithmetic (decode (readPoint m l.source)))) := by
  have calculated := residue_plan (decode (readPoint m l.source)) (fun _ => none)
  rw [native_inputs l m canonical] at calculated
  change (runPlan Operation.residue (inputValue l m) (fun _ => none) stages).bind output = _ at calculated
  exact Option.bind_eq_some_iff.mp calculated

end Crypto.BlsG1Double
