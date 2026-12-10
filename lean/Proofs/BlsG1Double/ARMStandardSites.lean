import Proofs.BlsG1Double.ARMStandardCode
import Proofs.BlsG1Double.MemoryPlan

set_option autoImplicit false
set_option maxRecDepth 20000

namespace Crypto.BlsG1Double.Standard.ARM64

open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)

def sites : List (Stage × Nat) := List.zip stages Crypto.BlsG1Double.StandardImage.arm64Calls

def checkedSites : List (Stage × Nat) → Nat → Nat → Bool
  | [], offset, finish => offset == finish
  | (stage, site) :: tail, offset, finish =>
    (site == offset+12) && decide (site < 2^64) && checkStraightLine program offset (arguments stage) &&
      decide (decodeAt program site = some (call stage site)) && checkedSites tail (site+4) finish

theorem exact_sites : checkedSites sites 40 376 = true := by decide +kernel

theorem exact_plan : sites.map Prod.fst = stages := by decide +kernel

theorem initialized : Crypto.BlsG1Double.initializedAfter stages (fun _ => false) = true := by decide +kernel

/-- Once an output slot differs from a temporary input, the field regions are disjoint. -/
theorem operand_output_disjoint {layout : Layout} (valid : layout.Valid) (operand : Operand) (output : Fin 10)
    (different : operand ≠ .temporary output) : (operand.region layout).Disjoint (workSlot layout output) := by
  cases operand with
  | input i =>
    intro p hit
    exact valid.inputWork p ⟨inputSlot_inside valid i p hit.1, workSlot_inside valid output p hit.2⟩
  | temporary i =>
    exact workSlots_disjoint valid i output (by intro eq; apply different; cases eq; rfl)

#print axioms exact_sites
#print axioms operand_output_disjoint

end Crypto.BlsG1Double.Standard.ARM64
