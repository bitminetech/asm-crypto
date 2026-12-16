import Proofs.KzgComputeCells.Layout
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1400000
namespace Crypto.Kzg.ComputeCells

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

theorem move_output (valid : b.output.Valid) (same : ∀ p, b.output.Contains p → n.cells p = m.cells p) :
    readCells b.output n = readCells b.output m := by
  have element (k : Nat) (hk : k < 8192) :
      readBytes n (slot b.output k).base 32 = readBytes m (slot b.output k).base 32 := by
    have fits : 32 * k + 32 ≤ b.output.bytes := by change 32 * k + 32 ≤ 262144;omega
    apply Vector.ext
    intro i hi
    simp only [readBytes,Vector.getElem_ofFn]
    exact congrArg UInt8.ofBitVec (read8_of_cell _ (same _
      (regionSlice_inside _ _ _ valid fits _ (caller_region_contains_offset _
        (regionSlice_valid _ _ _ valid fits) i hi))))
  apply Array.ext
  · simp [readCells]
  intro i hi hj
  simp only [readCells,Array.size_map,Array.size_range] at hi hj
  simp only [readCells,Array.getElem_map,Array.getElem_range,readCell]
  apply congrArg Vector.flatten
  apply Vector.ext
  intro j h
  simp only [Vector.getElem_ofFn]
  exact element _ (by omega)

#print axioms move_poly
#print axioms move_output
end Crypto.Kzg.ComputeCells
