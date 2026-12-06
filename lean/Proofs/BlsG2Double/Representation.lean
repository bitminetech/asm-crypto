import Proofs.BlsG2Double.MemoryPlan
import Proofs.BlsG2Double.Curve

set_option autoImplicit false

namespace Crypto.BlsG2Double

open Crypto.Poly1305 (Word)
open Crypto.BlsG1Double (runPlan stages output)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp6Mul (fromFp2 reduced)

def readPoint (m : Arm64.Memory) (p : Word) : Crypto.BlsG2Neg.Point :=
  ⟨(readFp2 m p).bytes, (readFp2 m (p + 96#64)).bytes, (readFp2 m (p + 192#64)).bytes⟩

def pointValue (m : Arm64.Memory) (p : Word) : Coordinates :=
  ((readFp2 m p).values, (readFp2 m (p + 96#64)).values, (readFp2 m (p + 192#64)).values)

theorem bytes_value (a : Crypto.BlsFp2Add.Coefficients) : representative a.bytes = a.values := by
  simp only [representative, Crypto.BlsFp2Add.Coefficients.bytes,
    Crypto.BlsFp2Add.Coefficients.values, Crypto.BlsFpNeg.ofLE_words]

theorem point_value (m : Arm64.Memory) (p : Word) :
    pointValue m p = (representative (readPoint m p).x,
      representative (readPoint m p).y, representative (readPoint m p).z) := by
  simp only [readPoint, pointValue, bytes_value]

theorem input_canonical (l : Layout) (m : Arm64.Memory) (canonical : ∀ i, reduced (inputValue l m i)) :
    Crypto.BlsG2Neg.Valid (readPoint m l.source) := by
  have a := canonical 0
  have b := canonical 1
  have c := canonical 2
  change reduced (readFp2 m (l.source + 0#64)).values at a
  rw [BitVec.add_zero] at a
  change reduced (readFp2 m (l.source + 96#64)).values at b
  change reduced (readFp2 m (l.source + 192#64)).values at c
  simp only [Crypto.BlsG2Neg.Valid, Crypto.BlsG2Neg.ValidCoordinate, Crypto.BlsFpNeg.Valid,
    readPoint, Crypto.BlsFp2Add.Coefficients.bytes, Crypto.BlsFpNeg.ofLE_words]
  exact ⟨a, b, c⟩

theorem native_inputs (l : Layout) (m : Arm64.Memory) (canonical : ∀ i, reduced (inputValue l m i)) :
    fromFp2 ∘ pointInput (decode (readPoint m l.source)) = inputValue l m := by
  funext i
  have same := decode_coordinates (readPoint m l.source) (input_canonical l m canonical)
  fin_cases i
  · have x := congrArg Prod.fst same
    simpa [coordinates, pointInput, Function.comp_def, readPoint, bytes_value,
      inputValue, inputSlot, pointRegion, BlsFp12Conjugate.slice] using x
  · have y := congrArg (fun p : Coordinates => p.2.1) same
    simpa [coordinates, pointInput, Function.comp_def, readPoint, bytes_value,
      inputValue, inputSlot, pointRegion, BlsFp12Conjugate.slice] using y
  · have z := congrArg (fun p : Coordinates => p.2.2) same
    simpa [coordinates, pointInput, Function.comp_def, readPoint, bytes_value,
      inputValue, inputSlot, pointRegion, BlsFp12Conjugate.slice] using z

theorem has_output (l : Layout) (m : Arm64.Memory) (canonical : ∀ i, reduced (inputValue l m i)) :
    ∃ result, runPlan residue (inputValue l m) (fun _ => none) stages = some result ∧
      output result = some (coordinates (arithmetic (decode (readPoint m l.source)))) := by
  have calculated := residue_plan (decode (readPoint m l.source)) (fun _ => none)
  rw [native_inputs l m canonical] at calculated
  change (runPlan residue (inputValue l m) (fun _ => none) stages).bind output = _ at calculated
  exact Option.bind_eq_some_iff.mp calculated

end Crypto.BlsG2Double
