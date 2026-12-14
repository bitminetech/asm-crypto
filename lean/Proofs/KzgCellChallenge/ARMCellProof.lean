import Proofs.KzgCellChallenge.ARMCellPayload

namespace Crypto.Kzg.CellChallenge.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (writeWords_perm writeWords_outside writeWords_byte read64_byte writeWords_canRead)

def proofSource {image : Image} {base : Word} (c : Invocation image base) (i : Nat) : Word :=
  c.request.proofs + BitVec.ofNat 64 (48 * i)

def proofRegion {image : Image} {base : Word} (c : Invocation image base) (i : Nat) : Region :=
  regionSlice (c.args.work (c.cpu.readReg64 .x2)) (recordOffset c.args i + 2064) 48

private theorem proof_fit {args : Inputs} {i : Nat} (within : i < args.entries.size) :
    recordOffset args i + 2064 + 48 ≤ workExtent args.commitments.size args.entries.size := by
  unfold recordOffset workExtent inputExtent
  omega

private theorem proof_area {image : Image} {base : Word} (c : Invocation image base) :
    (⟨c.request.proofs, 48 * c.args.entries.size⟩ : Region) ∈ shared c.request (codeRegions image base (c.cpu.readReg64 .x2)) := by
  simp [shared, RequestLayout.shared]

theorem proof_copy_ready {image : Image} {base : Word} {c : Invocation image base} {s : State}
    (view : SharedView c s) (i : Fin c.args.entries.size)
    (src : s.readReg64 .x9 = proofSource c i.val) (dst : s.readReg64 .x24 = (proofRegion c i.val).base) :
    FixedCopyGrants s := by
  let source : Region := ⟨c.request.proofs, 48 * c.args.entries.size⟩
  let work := c.args.work (c.cpu.readReg64 .x2)
  have sm : source ∈ shared c.request (codeRegions image base (c.cpu.readReg64 .x2)) := proof_area c
  have wm : work ∈ exclusive c.args (c.cpu.readReg64 .x0) (c.cpu.readReg64 .x2) (frame c.cpu) := by
    simp [work, exclusive]
  have sv := c.geometry.valid _ (List.mem_append_left _ sm)
  have wv := c.geometry.valid _ (List.mem_append_right _ wm)
  have fit : recordOffset c.args i.val + 2064 + 48 ≤ work.bytes := proof_fit i.isLt
  refine ⟨?_, ?_, ?_⟩
  · intro j
    rw [src, proofSource, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact view.read sm (48 * i.val + 8 * j.val) 8 (by
      change _ ≤ 48 * c.args.entries.size
      have := i.isLt
      have := j.isLt
      omega)
  · intro j
    rw [dst, proofRegion, regionSlice, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact view.write wm (recordOffset c.args i.val + 2064 + 8 * j.val) 8 (by have := j.isLt; omega)
  · intro j
    rw [src, dst, proofSource, BitVec.add_assoc, ← BitVec.ofNat_add]
    have inside := caller_region_contains_offset source sv (48 * i.val + j.val)
      (by change _ < 48 * _; have := i.isLt; have := j.isLt; omega)
    have outside : ¬(proofRegion c i.val).Contains (source.base + BitVec.ofNat 64 (48 * i.val + j.val)) :=
      fun hit => c.geometry.readWrite _ wm _ sm _ ⟨regionSlice_inside _ _ _ wv fit _ hit, inside⟩
    exact caller_outside_delta _ (regionSlice_valid _ _ _ wv fit) _ outside

set_option maxRecDepth 8192 in
theorem proof_copy_written {image : Image} {base : Word} {c : Invocation image base} {s : State}
    (view : SharedView c s) (i : Fin c.args.entries.size)
    (src : s.readReg64 .x9 = proofSource c i.val) (dst : s.readReg64 .x24 = (proofRegion c i.val).base) :
    let out := runDecoded copyFixed48 s
    SharedView c out ∧ ByteSpan out.mem (proofRegion c i.val).base ⟨c.args.entries[i].proof.toArray⟩ ∧
      ∀ p, ¬(proofRegion c i.val).Contains p → out.mem.cells p = s.mem.cells p := by
  let out := runDecoded copyFixed48 s
  let source : Region := ⟨c.request.proofs, 48 * c.args.entries.size⟩
  let work := c.args.work (c.cpu.readReg64 .x2)
  have sm : source ∈ shared c.request (codeRegions image base (c.cpu.readReg64 .x2)) := proof_area c
  have wm : work ∈ exclusive c.args (c.cpu.readReg64 .x0) (c.cpu.readReg64 .x2) (frame c.cpu) := by
    simp [work, exclusive]
  have sv := c.geometry.valid _ (List.mem_append_left _ sm)
  have wv := c.geometry.valid _ (List.mem_append_right _ wm)
  have fit : recordOffset c.args i.val + 2064 + 48 ≤ work.bytes := proof_fit i.isLt
  have effect := copy48_effect s (proof_copy_ready view i src dst)
  have outside (p : Word) (away : ¬(proofRegion c i.val).Contains p) : out.mem.cells p = s.mem.cells p := by
    change (runDecoded copyFixed48 s).mem.cells p = _
    rw [effect.2.1, dst]
    exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ (regionSlice_valid _ _ _ wv fit) p away)
  refine ⟨⟨?_, ?_, ?_⟩, ?_, outside⟩
  · intro p
    rw [effect.2.1, writeWords_perm]
    exact view.permissions p
  · intro p held
    obtain ⟨r, member, present⟩ := held
    have away : ¬(proofRegion c i.val).Contains p := fun hit =>
      c.geometry.readWrite _ wm _ member p ⟨regionSlice_inside _ _ _ wv fit p hit, present⟩
    exact (outside p away).trans (view.cells p ⟨_, member, present⟩)
  · intro p n allowed
    rw [effect.2.1]
    exact writeWords_canRead _ _ _ _ _ _ (view.readable p n allowed)
  · intro j
    have bound : j.val < 48 := by simpa only [ByteArray.size, Vector.size_toArray] using j.isLt
    let k : Fin 8 := ⟨j.val % 8, by omega⟩
    have split : 8 * (j.val / 8) + k.val = j.val := by dsimp [k]; omega
    have byte := writeWords_byte s.mem (s.readReg64 .x24) (sourceWord s) 6 (j.val / 8) k (by omega) (by decide)
    rw [← effect.2.1, dst, sourceWord, read64_byte, BitVec.add_assoc, ← BitVec.ofNat_add, split,
      BitVec.add_assoc, ← BitVec.ofNat_add, split, src, proofSource, BitVec.add_assoc, ← BitVec.ofNat_add] at byte
    have present := caller_region_contains_offset source sv (48 * i.val + j.val)
      (by change _ < 48 * _; have := i.isLt; omega)
    have same := read8_of_cell _ (view.cells _ ⟨_, sm, present⟩)
    rw [getElem!_pos (⟨c.args.entries[i].proof.toArray⟩ : ByteArray) j.val j.isLt]
    exact byte.trans (same.trans (c.encoded.proof i ⟨j.val, bound⟩))

end Crypto.Kzg.CellChallenge.ARM64
