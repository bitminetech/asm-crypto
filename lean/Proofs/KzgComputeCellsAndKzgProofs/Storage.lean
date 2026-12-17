import Proofs.KzgFk20.Stable
import Proofs.KzgComputeCellsAndKzgProofs.Layout
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1400000
namespace Crypto.Kzg.ComputeCellsAndKzgProofs

open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice_inside regionSlice_valid)
open Crypto.Kzg.BatchInverse (slot scalar_same words words_same)
open Crypto.Kzg.Fft (Canonical cells)
open Crypto.Kzg.ExtendedCells (readCells readCell)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.ChaCha20 (readBytes)
variable {m n : Arm64.Memory} {b : Buffers}

theorem move_poly (valid : b.Ready) (same : ∀ p, b.scratch.Contains p → n.cells p = m.cells p) :
    words b.poly n 0 4096 = words b.poly m 0 4096 ∧
    (Canonical b.poly m 4096 → Canonical b.poly n 4096) := by
  have fits (i : Nat) (hi : i < 4096) : 32 * i + 32 ≤ b.poly.bytes := by
    change 32 * i + 32 ≤ 131072
    omega
  have eq (i : Nat) (hi : i < 4096) (p : Address) (hit : (slot b.poly i).Contains p) :
      n.cells p = m.cells p :=
    same p (valid.poly_inside p (regionSlice_inside _ _ _ valid.poly_valid (fits i hi) p hit))
  constructor
  · exact words_same valid.poly_valid _ _ (by change 32 * (0 + 4096) ≤ 131072;decide)
      (fun i _ hi => eq i hi)
  · intro h i hi
    rw [cells,scalar_same (a := slot b.poly i) (regionSlice_valid _ _ _ valid.poly_valid (fits i hi)) rfl (eq i hi)]
    exact h i hi


theorem move_proofs {r : Fk20.Request} (valid : r.Valid) (same : ∀ p, r.out.Contains p → n.cells p = m.cells p) :
    Fk20.readProofs r.out n = Fk20.readProofs r.out m := by
  unfold Fk20.readProofs
  apply congrArg Array.ofFn
  funext i
  have hi : i.val < 128 := i.isLt
  exact Fk20.move_proof valid hi
    (fun p h => same p (valid.proof_inside hi p h))

end Crypto.Kzg.ComputeCellsAndKzgProofs
