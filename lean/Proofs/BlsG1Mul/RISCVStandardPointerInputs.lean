import Proofs.BlsG1Mul.RISCVStandardSelectionPreserved

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.BlsG1Double (pointValue)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem selection_pointer_inputs (s t : CPU) (point : t.reg 20#5 = s.reg 20#5) (scalar : t.reg 18#5 = s.reg 18#5)
    (res : SelectionResources s)
    (frame : ∀ p, ¬(activeStack s).Contains p → t.mem.cells p = s.mem.cells p) :
    pointValue t.mem (t.reg 20#5) = pointValue s.mem (s.reg 20#5) ∧
    readLimbs t.mem (t.reg 18#5) = readLimbs s.mem (s.reg 18#5) := by
  have pt : pointValue t.mem (s.reg 20#5) = pointValue s.mem (s.reg 20#5) := by
    apply Crypto.BlsG1Add.Standard.RISCV64.point_agrees _ _ _ res.pointRead.valid
    intro p hit
    exact frame p (fun overlap => res.pointAway p ⟨overlap, hit⟩)
  have sc := Crypto.P256.PointLoad.read_limbs_on res.scalarRead.valid
    (fun p hit => frame p (fun overlap => res.scalarAway p ⟨overlap, hit⟩)) 0 (by change 0 + 32 ≤ 32; decide)
  rw [point, scalar]
  exact ⟨pt, by simpa [scalarRegion] using sc⟩

#print axioms selection_pointer_inputs
end Crypto.BlsG1Mul.Standard.RISCV64
