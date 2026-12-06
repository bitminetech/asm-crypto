import Proofs.KzgCellChallenge.WorkspaceEncoding
import Proofs.HMACSHA256.RegionSlice

namespace Crypto.Kzg.CellChallenge

open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)

theorem span_precedes_write (work : Region) (valid : work.Valid)
    {m after : Arm64.Memory} {bytes : ByteArray} {offset written width : Nat}
    (ordered : offset + bytes.size ≤ written) (fits : written + width ≤ work.bytes)
    (unchanged : ∀ p, ¬(regionSlice work written width).Contains p → after.cells p = m.cells p)
    (span : ByteSpan m (work.base + BitVec.ofNat 64 offset) bytes) :
    ByteSpan after (work.base + BitVec.ofNat 64 offset) bytes := by
  have apart := regionSlices_disjoint work offset bytes.size written width valid ordered fits
  have left := regionSlice_valid work offset bytes.size valid (by omega)
  intro i
  have member := caller_region_contains_offset _ left i.val i.isLt
  exact (read8_of_cell _ (unchanged _ (fun hit => apart _ ⟨member, hit⟩))).trans (span i)

theorem entry_bytes {m : Arm64.Memory} {p : Address} {entry : Entry}
    (commitment : ByteSpan m p (eight entry.commitmentIndex.toNat))
    (cell : ByteSpan m (p + 8#64) (eight entry.cellIndex.toNat))
    (evaluations : ByteSpan m (p + 16#64) ⟨(encodeCell entry.evaluations).toArray⟩)
    (proof : ByteSpan m (p + 2064#64) ⟨entry.proof.toArray⟩) :
    ByteSpan m p (encodeEntry entry) := by
  have width (n : Nat) : (eight n).size = 8 := by simp [eight, ByteArray.size]
  have payload : (⟨(encodeCell entry.evaluations).toArray⟩ : ByteArray).size = 2048 := by
    simp only [ByteArray.size, Vector.size_toArray]
    decide
  unfold encodeEntry
  apply ByteSpan.append
  · apply ByteSpan.append
    · exact commitment.append (by simpa only [width] using cell)
    · simpa only [ByteArray.size_append, width] using evaluations
  · simpa only [ByteArray.size_append, width, payload] using proof

end Crypto.Kzg.CellChallenge
