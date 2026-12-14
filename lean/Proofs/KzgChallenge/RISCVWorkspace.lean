import Proofs.KzgChallenge.RISCVTranscript

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Crypto.Kzg.Challenge.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline
open Crypto.HMACSHA256 (EncodedByteList copy_offset_distance outside_span_of_offset)
open Crypto.HMACSHA256.ARM64 (writeWords_outside writeWords_word writeWords_byte read64_byte read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset read8_of_cell)

theorem commitment_cursor {base : Addr} {s copied : CPU}
    (h : CopyPrefix (blobStart base s) copied 16384 16384) :
    (readyCommitment copied).reg 14#5 = s.reg 11#5 ∧
    (readyCommitment copied).reg 13#5 = scratchData s + 131128#64 ∧
    (readyCommitment copied).reg 15#5 = 48#64 := by
  have a := h.preserved 19#5 (by decide) (by decide) (by decide) (by decide)
  have b := (blob_regs base s).2.2.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · simpa (config := {decide := true}) [readyCommitment] using a.trans b
  · simp (config := {decide := true}) [readyCommitment, h.dest, (blob_regs base s).2.1, BitVec.add_assoc]
  · simp (config := {decide := true}) [readyCommitment]

private theorem initial_shared {image : Image} {base : Addr} (c : Invocation image base) (p : Addr)
    (shared : (scope image base c.cpu).shared p) :
    (blobStart base c.cpu).mem.cells p = c.cpu.mem.cells p := by
  obtain ⟨r, member, here⟩ := shared
  have wm : workRegion c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
  have sm : ownedStack c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
  have wv := c.valid _ (List.mem_append_right _ wm)
  have sv := c.valid _ (List.mem_append_right _ sm)
  have W := caller_outside_delta _ wv p (fun hit => c.borrow _ wm _ member p ⟨hit, here⟩)
  have S := caller_outside_delta _ sv p (fun hit => c.borrow _ sm _ member p ⟨hit, here⟩)
  change 131232 ≤ (p - scratchData c.cpu).toNat at W
  change 592 ≤ (p - (ownedStack c.cpu).base).toNat at S
  rw [prefix_memory, writeWords_outside _ _ _ _ _ (by omega)]
  apply Crypto.HMACSHA256.RISCV64.enteredFrame_outside
  have rel : c.cpu.reg 2#5 - (BitVec.ofNat 64 112) + BitVec.ofNat 64 0 =
      (ownedStack c.cpu).base + BitVec.ofNat 64 480 := by
    change c.cpu.reg 2#5 - 112#64 + 0#64 = c.cpu.reg 2#5 - 592#64 + 480#64
    bv_omega
  change 104 ≤ (p - (c.cpu.reg 2#5 - BitVec.ofNat 64 112 + BitVec.ofNat 64 0)).toNat
  rw [rel, copy_offset_distance _ _ _ (by omega)]
  omega

theorem copy_byte {s out : CPU} {count : Nat} (done : CopyPrefix s out count count)
    (i : Nat) (within : i < 8 * count) (bound : 8 * count < 2 ^ 64) :
    out.mem.read8 (s.reg 13#5 + BitVec.ofNat 64 i) = s.mem.read8 (s.reg 14#5 + BitVec.ofNat 64 i) := by
  let word := i / 8
  let byte : Fin 8 := ⟨i % 8, by omega⟩
  have split : 8 * word + byte.val = i := by simp [word, byte, Nat.div_add_mod]
  have value := writeWords_byte s.mem (s.reg 13#5)
    (fun j => s.mem.read64 (s.reg 14#5 + BitVec.ofNat 64 (8 * j))) count word byte
    (by dsimp [word]; omega) bound
  rw [read64_byte, BitVec.add_assoc, ← BitVec.ofNat_add, split,
    BitVec.add_assoc, ← BitVec.ofNat_add, split] at value
  rw [done.memory]
  exact value

theorem copied_workspace_frame {image : Image} {base : Addr} (c : Invocation image base)
    {blobbed out : CPU} (first : CopyPrefix (blobStart base c.cpu) blobbed 16384 16384)
    (second : CopyPrefix (readyCommitment blobbed) out 6 6)
    (p : Addr) (outside : ¬(workRegion c.cpu).Contains p) :
    out.mem.cells p = (framed c.cpu).mem.cells p := by
  have wm : workRegion c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
  have valid := c.valid _ (List.mem_append_right _ wm)
  have far := caller_outside_delta _ valid p outside
  change 131232 ≤ (p - scratchData c.cpu).toNat at far
  rw [second.memory, (commitment_cursor first).2.1, writeWords_outside]
  · change blobbed.mem.cells p = _
    rw [first.memory, (blob_regs base c.cpu).2.1, writeWords_outside]
    · rw [prefix_memory]
      exact writeWords_outside _ _ _ _ _ (by omega)
    · rw [← show BitVec.ofNat 64 56 = 56#64 from rfl, copy_offset_distance _ _ _ (by omega)]
      omega
  · rw [← show BitVec.ofNat 64 131128 = 131128#64 from rfl, copy_offset_distance _ _ _ (by omega)]
    omega

private theorem prefix_byte_checked :
    ∀ i : Fin 32, (prefixWord ((24 + i.val) / 8)).extractLsb' (8 * ((24 + i.val) % 8)) 8 =
      transcriptPrefix[i.val]!.toBitVec := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem workspace_encoded {image : Image} {base : Addr} (c : Invocation image base)
    {blobbed out : CPU} (blobDone : CopyPrefix (blobStart base c.cpu) blobbed 16384 16384)
    (commitDone : CopyPrefix (readyCommitment blobbed) out 6 6) :
    EncodedByteList out.mem (scratchData c.cpu) (message c.blob c.commitment) := by
  let p := scratchData c.cpu
  let initial := blobStart base c.cpu
  have l := blob_regs base c.cpu
  have r := commitment_cursor blobDone
  have beforeCommit (off : Nat) (below : off < 131128) :
      out.mem.cells (p + BitVec.ofNat 64 off) = blobbed.mem.cells (p + BitVec.ofNat 64 off) := by
    rw [commitDone.memory, r.2.1]
    exact writeWords_outside _ _ _ _ _
      (outside_span_of_offset p off 131128 48 (.inl below) (by decide) (by omega))
  have beforeBlob (off : Nat) (below : off < 56) :
      blobbed.mem.cells (p + BitVec.ofNat 64 off) = initial.mem.cells (p + BitVec.ofNat 64 off) := by
    rw [blobDone.memory, l.2.1]
    exact writeWords_outside _ _ _ _ _
      (outside_span_of_offset p off 56 131072 (.inl below) (by decide) (by omega))
  have header (i : Fin 3) :
      out.mem.read64 (p + BitVec.ofNat 64 (8 * i.val)) = prefixWord i.val := by
    have agree : out.mem.read64 (p + BitVec.ofNat 64 (8 * i.val)) =
        initial.mem.read64 (p + BitVec.ofNat 64 (8 * i.val)) := by
      apply read64_eq_of_cells
      intro j
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (beforeCommit _ (by have := i.isLt; have := j.isLt; omega)).trans
        (beforeBlob _ (by have := i.isLt; have := j.isLt; omega))
    rw [agree, prefix_memory]
    exact writeWords_word _ _ _ _ _ (by have := i.isLt; omega) (by decide)
  refine encoded_workspace _ p c.blob c.commitment ?_ ?_ ?_ ?_ ?_ ?_
  · simpa [prefixWord] using header 0
  · exact header 1
  · exact header 2
  · intro i
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 24 = (24#64) from rfl, ← BitVec.ofNat_add]
    have earlier := (beforeCommit (24 + i.val) (by have := i.isLt; omega)).trans
      (beforeBlob _ (by have := i.isLt; omega))
    rw [read8_of_cell _ earlier, prefix_memory]
    let word := (24 + i.val) / 8
    let byte : Fin 8 := ⟨(24 + i.val) % 8, by omega⟩
    have split : 8 * word + byte.val = 24 + i.val := by simp [word, byte, Nat.div_add_mod]
    have value := writeWords_byte (framed c.cpu).mem p prefixWord 7 word byte
      (by dsimp [word]; have := i.isLt; omega) (by decide)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, split] at value
    exact value.trans (prefix_byte_checked i)
  · intro i
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 56 = (56#64) from rfl, ← BitVec.ofNat_add]
    have keep := beforeCommit (56 + i.val) (by have := i.isLt; omega)
    rw [read8_of_cell _ keep]
    have v := copy_byte blobDone i.val i.isLt (by decide)
    rw [l.1, l.2.1, BitVec.add_assoc, ← show BitVec.ofNat 64 56 = (56#64) from rfl, ← BitVec.ofNat_add] at v
    rw [v]
    have bm : blobRegion c.cpu ∈ sharedRegions image base c.cpu := by simp [sharedRegions]
    have valid := c.valid _ (List.mem_append_left _ bm)
    have cells := initial_shared c _ ⟨_, bm, caller_region_contains_offset _ valid _ i.isLt⟩
    exact (read8_of_cell _ cells).trans (c.blobBytes i)
  · intro i
    have v := copy_byte commitDone i.val i.isLt (by decide)
    rw [r.1, r.2.1] at v
    rw [v]
    let addr := c.cpu.reg 11#5 + BitVec.ofNat 64 i.val
    change blobbed.mem.read8 addr = _
    have wm : workRegion c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
    have cm : commitmentRegion c.cpu ∈ sharedRegions image base c.cpu := by simp [sharedRegions]
    have wv := c.valid _ (List.mem_append_right _ wm)
    have cv := c.valid _ (List.mem_append_left _ cm)
    have there : (commitmentRegion c.cpu).Contains addr := caller_region_contains_offset _ cv _ i.isLt
    let window := Crypto.HMACSHA256.regionSlice (workRegion c.cpu) 56 131072
    have valid := Crypto.HMACSHA256.regionSlice_valid (workRegion c.cpu) 56 131072 wv (by change _ ≤ 131232; decide)
    have away : ¬window.Contains addr := fun hit =>
      c.borrow _ wm _ cm addr ⟨Crypto.HMACSHA256.regionSlice_inside _ _ _ wv (by change _ ≤ 131232; decide) _ hit, there⟩
    have delta := caller_outside_delta window valid addr away
    have cells : blobbed.mem.cells addr = initial.mem.cells addr := by
      rw [blobDone.memory, l.2.1]
      exact writeWords_outside _ _ _ _ _ delta
    exact (read8_of_cell _ (cells.trans (initial_shared c _ ⟨_, cm, there⟩))).trans (c.commitmentBytes i)

end Crypto.Kzg.Challenge.RISCV64
