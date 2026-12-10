import Proofs.BlsG1AddSelect.Inputs
import Proofs.BlsFp6Mul.RISCVMemoryView

set_option autoImplicit false

namespace Crypto.BlsG1AddSelect

open Crypto.Baseline (BorrowScope)
open Crypto.Poly1305 (Word)
open Crypto.BlsG1Double (readPoint pointValue)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.BlsFpNeg.ARM64 (readWords)

theorem readPoint_view (sc : BorrowScope) (m : Arm64.Memory) (p : Word) :
    readPoint (restrictMem sc m) p = readPoint m p := by
  simp only [readPoint, readWords, restricted_read64]

theorem pointValue_view (sc : BorrowScope) (m : Arm64.Memory) (p : Word) :
    pointValue (restrictMem sc m) p = pointValue m p := by
  rw [Crypto.BlsG1Double.point_value, readPoint_view, ← Crypto.BlsG1Double.point_value]

theorem Workspace.restrict {l : Layout} {m : Arm64.Memory} (w : Workspace l m) (sc : BorrowScope) :
    Workspace l (restrictMem sc m) := by
  have coordinates_view (p : Word) : Crypto.BlsFp2Mul.fieldValue (restrictMem sc m) p =
      Crypto.BlsFp2Mul.fieldValue m p := by
    simp only [Crypto.BlsFp2Mul.fieldValue, readWords, restricted_read64]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [readPoint_view] using w.canonical
  · simpa only [readPoint_view] using w.curve
  · simpa only [readPoint_view, coordinates_view] using w.u1
  · simpa only [readPoint_view, coordinates_view] using w.u2
  · simpa only [readPoint_view, coordinates_view] using w.s1
  · simpa only [readPoint_view, coordinates_view] using w.s2
  · simpa only [readPoint_view, pointValue_view] using w.doubled
  · simpa only [readPoint_view, pointValue_view] using w.generic

end Crypto.BlsG1AddSelect
