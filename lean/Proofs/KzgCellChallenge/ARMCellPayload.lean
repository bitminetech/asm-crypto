import Proofs.KzgCellChallenge.ARMCellLoop
import Proofs.KzgCellChallenge.ARMCommitData

namespace Crypto.Kzg.CellChallenge.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (writeWords_outside writeWords_perm writeWords_canRead)

attribute [local irreducible] copyBlocks

def cellSource {image : Image} {base : Word} (c : Invocation image base) (i : Nat) : Word :=
  c.request.cells + BitVec.ofNat 64 (2048 * i)

def recordOffset (args : Inputs) (i : Nat) : Nat := 72 + 48 * args.commitments.size + 2112 * i

def payloadRegion {image : Image} {base : Word} (c : Invocation image base) (i : Nat) : Region :=
  regionSlice (c.args.work (c.cpu.readReg64 .x2)) (recordOffset c.args i + 16) 2048

private theorem payload_fits {args : Inputs} {i : Nat} (within : i < args.entries.size) :
    recordOffset args i + 16 + 2048 ≤ workExtent args.commitments.size args.entries.size := by
  unfold recordOffset workExtent inputExtent
  omega

private theorem cell_region {image : Image} {base : Word} (c : Invocation image base) :
    (⟨c.request.cells, 2048 * c.args.entries.size⟩ : Region) ∈ shared c.request (codeRegions image base (c.cpu.readReg64 .x2)) := by
  simp [shared, RequestLayout.shared]

theorem cell_payload_ready {image : Image} {base : Word} {c : Invocation image base} {s : State}
    (view : SharedView c s) (i : Fin c.args.entries.size)
    (src : s.readReg64 .x9 = cellSource c i.val) (dst : s.readReg64 .x24 = (payloadRegion c i.val).base) :
    CellCopyGrants s 128 := by
  let cells : Region := ⟨c.request.cells, 2048 * c.args.entries.size⟩
  let work := c.args.work (c.cpu.readReg64 .x2)
  have cellMem : cells ∈ shared c.request (codeRegions image base (c.cpu.readReg64 .x2)) := cell_region c
  have workMem : work ∈ exclusive c.args (c.cpu.readReg64 .x0) (c.cpu.readReg64 .x2) (frame c.cpu) := by
    simp [work, exclusive]
  have cellValid := c.geometry.valid _ (List.mem_append_left _ cellMem)
  have workValid := c.geometry.valid _ (List.mem_append_right _ workMem)
  have fit : recordOffset c.args i.val + 16 + 2048 ≤ work.bytes := payload_fits i.isLt
  refine ⟨?_, ?_, ?_⟩
  · intro j within
    rw [src, cellSource, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact view.read cellMem (2048 * i.val + 8 * j) 8 (by change _ ≤ 2048 * _; have := i.isLt; omega)
  · intro j within
    rw [dst, payloadRegion, regionSlice, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact view.write workMem (recordOffset c.args i.val + 16 + 8 * j) 8 (by omega)
  · intro j within
    rw [src, dst, cellSource, BitVec.add_assoc, ← BitVec.ofNat_add]
    have present := caller_region_contains_offset cells cellValid (2048 * i.val + j)
      (by change _ < 2048 * _; have := i.isLt; omega)
    have away : ¬(payloadRegion c i.val).Contains (cells.base + BitVec.ofNat 64 (2048 * i.val + j)) :=
      fun hit => c.geometry.readWrite _ workMem _ cellMem _
        ⟨regionSlice_inside _ _ _ workValid fit _ hit, present⟩
    exact caller_outside_delta _ (regionSlice_valid _ _ _ workValid fit) _ away

set_option maxRecDepth 8192 in
theorem cell_payload_written {image : Image} {base : Word} {c : Invocation image base} {s : State}
    (view : SharedView c s) (i : Fin c.args.entries.size)
    (src : s.readReg64 .x9 = cellSource c i.val) (dst : s.readReg64 .x24 = (payloadRegion c i.val).base)
    (count : s.readReg64 .x12 = 128#64) :
    let out := copyBlocks s 128
    SharedView c out ∧ ByteSpan out.mem (payloadRegion c i.val).base ⟨(encodeCell c.args.entries[i].evaluations).toArray⟩ ∧
      ∀ p, ¬(payloadRegion c i.val).Contains p → out.mem.cells p = s.mem.cells p := by
  let out := copyBlocks s 128
  let cells : Region := ⟨c.request.cells, 2048 * c.args.entries.size⟩
  let work := c.args.work (c.cpu.readReg64 .x2)
  have cellMem : cells ∈ shared c.request (codeRegions image base (c.cpu.readReg64 .x2)) := cell_region c
  have workMem : work ∈ exclusive c.args (c.cpu.readReg64 .x0) (c.cpu.readReg64 .x2) (frame c.cpu) := by
    simp [work, exclusive]
  have cellValid := c.geometry.valid _ (List.mem_append_left _ cellMem)
  have workValid := c.geometry.valid _ (List.mem_append_right _ workMem)
  have fit : recordOffset c.args i.val + 16 + 2048 ≤ work.bytes := payload_fits i.isLt
  have grants := cell_payload_ready view i src dst
  have effect := cell_copy_prefix s 128 128 (by decide) (by decide) (by decide) count grants
  have outside (p : Word) (away : ¬(payloadRegion c i.val).Contains p) : out.mem.cells p = s.mem.cells p := by
    rw [effect.memory, dst]
    exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ (regionSlice_valid _ _ _ workValid fit) p away)
  refine ⟨⟨?_, ?_, ?_⟩, ?_, outside⟩
  · intro p
    rw [effect.memory, writeWords_perm]
    exact view.permissions p
  · intro p held
    obtain ⟨r, member, present⟩ := held
    have away : ¬(payloadRegion c i.val).Contains p := fun hit =>
      c.geometry.readWrite _ workMem _ member p ⟨regionSlice_inside _ _ _ workValid fit p hit, present⟩
    exact (outside p away).trans (view.cells p ⟨_, member, present⟩)
  · intro p n allowed
    rw [effect.memory]
    exact writeWords_canRead _ _ _ _ _ _ (view.readable p n allowed)
  · intro j
    have jFit : j.val < 2048 := by simpa only [ByteArray.size, Vector.size_toArray] using j.isLt
    have byte := cell_copy_bytes s 128 (by decide) (by decide) count grants j.val jFit
    rw [dst, src, cellSource, BitVec.add_assoc, ← BitVec.ofNat_add] at byte
    have present := caller_region_contains_offset cells cellValid (2048 * i.val + j.val)
      (by change _ < 2048 * _; have := i.isLt; omega)
    have same := read8_of_cell _ (view.cells _ ⟨_, cellMem, present⟩)
    rw [getElem!_pos _ j.val j.isLt]
    exact byte.trans (same.trans (c.encoded.cell i ⟨j.val, jFit⟩))

end Crypto.Kzg.CellChallenge.ARM64
