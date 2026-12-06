import Proofs.KzgCellChallenge.ARMCellIndices
import Proofs.KzgCellChallenge.ARMCellProof

namespace Crypto.Kzg.CellChallenge.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_subset regionSlices_disjoint)

def recordRegion {image : Image} {base : Word} (c : Invocation image base) (i : Nat) : Region :=
  regionSlice (c.args.work (c.cpu.readReg64 .x2)) (recordOffset c.args i) 2112

theorem record_fits (args : Inputs) (i : Nat) (within : i < args.entries.size) :
    recordOffset args i + 2112 ≤ workExtent args.commitments.size args.entries.size := by
  unfold recordOffset workExtent inputExtent
  omega

theorem work_valid {image : Image} {base : Word} (c : Invocation image base) :
    (c.args.work (c.cpu.readReg64 .x2)).Valid :=
  c.geometry.valid _ (List.mem_append_right _ (by simp [exclusive]))

theorem record_indices_inside {image : Image} {base : Word} (c : Invocation image base)
    (i : Fin c.args.entries.size) (p : Word) :
    (indicesRegion c i.val).Contains p → (recordRegion c i.val).Contains p :=
  regionSlice_subset _ _ _ _ _ (work_valid c) (by omega) (by omega) (record_fits _ _ i.isLt) p

theorem record_payload_inside {image : Image} {base : Word} (c : Invocation image base)
    (i : Fin c.args.entries.size) (p : Word) :
    (payloadRegion c i.val).Contains p → (recordRegion c i.val).Contains p :=
  regionSlice_subset _ _ _ _ _ (work_valid c) (by omega) (by omega) (record_fits _ _ i.isLt) p

theorem record_proof_inside {image : Image} {base : Word} (c : Invocation image base)
    (i : Fin c.args.entries.size) (p : Word) :
    (proofRegion c i.val).Contains p → (recordRegion c i.val).Contains p :=
  regionSlice_subset _ _ _ _ _ (work_valid c) (by omega) (by omega) (record_fits _ _ i.isLt) p

theorem span_before {image : Image} {base : Word} (c : Invocation image base)
    {s t : Arm64.Memory} {bytes : ByteArray} {off written length : Nat}
    (ordered : off + bytes.size ≤ written)
    (fits : written + length ≤ workExtent c.args.commitments.size c.args.entries.size)
    (stable : ∀ p, ¬(regionSlice (c.args.work (c.cpu.readReg64 .x2)) written length).Contains p →
      t.cells p = s.cells p)
    (span : ByteSpan s (c.cpu.readReg64 .x2 + BitVec.ofNat 64 off) bytes) :
    ByteSpan t (c.cpu.readReg64 .x2 + BitVec.ofNat 64 off) bytes := by
  let work := c.args.work (c.cpu.readReg64 .x2)
  have disjoint := regionSlices_disjoint work off bytes.size written length (work_valid c) ordered fits
  have valid := regionSlice_valid work off bytes.size (work_valid c) (by change _ ≤ workExtent _ _; omega)
  intro j
  have point := caller_region_contains_offset _ valid j.val j.isLt
  exact (read8_of_cell _ (stable _ (fun hit => disjoint _ ⟨point, hit⟩))).trans (span j)

end Crypto.Kzg.CellChallenge.ARM64
