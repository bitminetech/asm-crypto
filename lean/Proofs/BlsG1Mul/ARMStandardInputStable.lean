import Proofs.BlsG1Mul.ARMStandardSelectionResources
import Proofs.BlsG1Mul.ARMStandardCodePreserve
import Proofs.BlsG1Add.ARMStandardSelectorComplete

set_option autoImplicit false
set_option maxRecDepth 14000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.BlsG1Double (pointValue)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

theorem input_point_stable {s t : State} (res : SelectionResources s)
    (outside : ∀ p, ¬(activeStack s).Contains p → t.mem.cells p = s.mem.cells p) :
    pointValue t.mem (s.readReg64 .x20) = pointValue s.mem (s.readReg64 .x20) := by
  apply Crypto.BlsG1Add.Standard.ARM64.point_agrees _ _ _ res.pointValid
  intro p hit
  exact outside p (fun stack => res.pointAway p ⟨stack,hit⟩)

theorem input_scalar_stable {s t : State} (res : SelectionResources s)
    (outside : ∀ p, ¬(activeStack s).Contains p → t.mem.cells p = s.mem.cells p) :
    readLimbs t.mem (s.readReg64 .x22) = readLimbs s.mem (s.readReg64 .x22) := by
  have h (off : Nat) (bound : off+8 ≤ 32) := frame_read64 res.scalarValid res.scalarAway outside off bound
  have a : t.mem.read64 (s.readReg64 .x22) = s.mem.read64 (s.readReg64 .x22) := by simpa [scalarRegion] using h 0 (by decide)
  have b : t.mem.read64 (s.readReg64 .x22+8#64) = s.mem.read64 (s.readReg64 .x22+8#64) := h 8 (by decide)
  have c : t.mem.read64 (s.readReg64 .x22+16#64) = s.mem.read64 (s.readReg64 .x22+16#64) := h 16 (by decide)
  have d : t.mem.read64 (s.readReg64 .x22+24#64) = s.mem.read64 (s.readReg64 .x22+24#64) := h 24 (by decide)
  simp only [readLimbs, a, b, c, d]

theorem scalar_bit_stable {s t : State} (res : SelectionResources s)
    (ptr : t.readReg64 .x22 = s.readReg64 .x22)
    (outside : ∀ p, ¬(activeStack s).Contains p → t.mem.cells p = s.mem.cells p)
    (i : Fin 256) : scalarBit t i = scalarBit s i := by
  simp only [scalarBit, ptr, input_scalar_stable res outside]

#print axioms input_point_stable
#print axioms scalar_bit_stable
end Crypto.BlsG1Mul.ARM64.Standard
