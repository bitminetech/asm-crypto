import Proofs.HKDFSHA256.SeedMemory

namespace Crypto.HKDFSHA256

open Crypto.ARM64.Imported Crypto.Baseline Crypto.Reference EthLib.Cryptography.Hash
open Crypto.HMACSHA256 (appended_bytes regionSlice regionSlice_valid regionSlices_disjoint)

def blockOutputSlice (b : ExpandBuffers) (length iteration : Nat) : Region :=
  regionSlice b.output (24 + 32 * iteration) (min (length - 32 * iteration) 32)

theorem output_slice_fits {b info length iteration} (room : ExpandRoom b info length)
    (more : iteration < hkdfBlockCount length) :
    24 + 32 * iteration + min (length - 32 * iteration) 32 ≤ b.output.bytes := by
  have h := (hkdfMoreBlocks length iteration).mpr more
  have left := Nat.min_le_left (length - 32 * iteration) 32
  have fit : 24 + length ≤ b.output.bytes := room.output
  omega

theorem append_output_bytes {b code prk info length iteration} {head ready out : Arm64.Memory}
    (valid : b.Valid code) (room : ExpandRoom b info length) (more : iteration < hkdfBlockCount length)
    (before : ∀ i : Fin (hkdfPrefix prk info.bytes length iteration).size,
      head.read8 (b.output.base + 24#64 + BitVec.ofNat 64 i.val) = (hkdfPrefix prk info.bytes length iteration)[i.val]!.toBitVec)
    (stable : ∀ p, b.output.Contains p → ready.cells p = head.cells p)
    (frame : MemoryFrame (blockOutputSlice b length iteration).Contains ready out)
    (new : ∀ i : Fin (min (length - 32 * iteration) 32),
      out.read8 ((blockOutputSlice b length iteration).base + BitVec.ofNat 64 i.val) =
        (Hkdf.block prk info.bytes (iteration + 1))[i.val]!.toBitVec) :
    ∀ i : Fin (hkdfPrefix prk info.bytes length (iteration + 1)).size,
      out.read8 (b.output.base + 24#64 + BitVec.ofNat 64 i.val) =
        (hkdfPrefix prk info.bytes length (iteration + 1))[i.val]!.toBitVec := by
  intro i
  let progress := 32 * iteration
  let amount := min (length - progress) 32
  let older := hkdfPrefix prk info.bytes length iteration
  let digest := Hkdf.block prk info.bytes (iteration + 1)
  let payload := blockOutputSlice b length iteration
  have little : progress < length := (hkdfMoreBlocks length iteration).mpr more
  have oldSize : older.size = progress := by simp [older, progress, Nat.min_eq_right little.le]
  have appended : hkdfPrefix prk info.bytes length (iteration + 1) = older ++ digest.extract 0 amount :=
    hkdfPrefix_step _ _ _ _
  have digestSize : digest.size = 32 := Hmac.hmac_size _ _
  have amountBound : amount ≤ 32 := Nat.min_le_right _ _
  have freshCount : (digest.extract 0 amount).size = amount := by
    rw [ByteArray.size_extract, digestSize]
    simpa using amountBound
  have absolute : i.val < (older ++ digest.extract 0 amount).size := by
    rw [← appended]
    exact i.isLt
  have payloadFits := output_slice_fits room more
  have outRoom : 24 + length ≤ b.output.bytes := room.output
  apply Eq.trans _ (congrArg (fun a : ByteArray => a[i.val]!.toBitVec) appended).symm
  apply appended_bytes out (b.output.base + 24#64) older _ _ _ ⟨i.val, absolute⟩
  · intro k
    have early : k.val < progress := oldSize ▸ k.isLt
    have loc : b.output.Contains (b.output.base + 24#64 + BitVec.ofNat 64 k.val) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ valid.output _ (by dsimp [progress, amount] at *; omega)
    have off : ¬ payload.Contains (b.output.base + 24#64 + BitVec.ofNat 64 k.val) := by
      intro hit
      have other : (regionSlice b.output 24 progress).Contains (b.output.base + 24#64 + BitVec.ofNat 64 k.val) :=
        caller_region_contains_offset _ (regionSlice_valid _ _ _ valid.output (by dsimp [progress] at *; omega)) _ early
      exact regionSlices_disjoint _ _ _ _ _ valid.output (by omega : 24 + progress ≤ 24 + progress)
        payloadFits _ ⟨other, hit⟩
    rw [frame.read8 off, read8_of_cell _ (stable _ loc)]
    exact before k
  · intro k
    let j := k.val
    have jFit : j < amount := freshCount ▸ k.isLt
    have address : payload.base = b.output.base + 24#64 + BitVec.ofNat 64 older.size := by
      simp only [payload, blockOutputSlice, regionSlice, oldSize, BitVec.ofNat_add, BitVec.add_assoc, progress]
    have size : j < digest.size := by rw [digestSize]; omega
    rw [← address]
    exact (new ⟨j, jFit⟩).trans (by
      change digest[j]!.toBitVec = (digest.extract 0 amount)[j]!.toBitVec
      rw [getElem!_pos (digest.extract 0 amount) j k.isLt, ByteArray.getElem_extract, getElem!_pos digest j size]
      simp only [Nat.zero_add])

theorem output_header_stable {b code info length iteration} {head ready out : Arm64.Memory}
    (valid : b.Valid code) (room : ExpandRoom b info length) (more : iteration < hkdfBlockCount length)
    (stable : ∀ p, b.output.Contains p → ready.cells p = head.cells p)
    (frame : MemoryFrame (blockOutputSlice b length iteration).Contains ready out)
    (off : Nat) (inside : off + 8 ≤ 24) :
    out.read64 (b.output.base + BitVec.ofNat 64 off) = head.read64 (b.output.base + BitVec.ofNat 64 off) := by
  have fits : 24 + length ≤ b.output.bytes := room.output
  have payloadFits := output_slice_fits room more
  have different := regionSlices_disjoint b.output 0 24 (24 + 32 * iteration) (min (length - 32 * iteration) 32)
    valid.output (by omega) payloadFits
  have keep := frame.read_word (regionSlice b.output 0 24) (regionSlice_valid _ _ _ valid.output (by omega))
    (fun p header hit => different p ⟨header, hit⟩) off inside
  rw [show (regionSlice b.output 0 24).base = b.output.base from by simp [regionSlice]] at keep
  refine keep.trans (Crypto.HMACSHA256.ARM64.read64_eq_of_cells _ ?_)
  intro i
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact stable _ (caller_region_contains_offset _ valid.output _ (by have := i.isLt; omega))

end Crypto.HKDFSHA256
