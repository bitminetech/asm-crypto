import Proofs.KzgChallenge.X86Transcript

set_option autoImplicit false

namespace Crypto.Kzg.Challenge.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset read8_of_cell)
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords_outside writeWords_byte writeWords_word)

def blobWindow (s : Cpu) : Region := regionSlice (workRegion s) 56 131072
def commitmentWindow (s : Cpu) : Region := regionSlice (workRegion s) 131128 48

theorem saved_args_at_blob (s : Cpu) :
    (blobStart s).regs.get .rbx = s.regs.get .rdi ∧
    (blobStart s).regs.get .r12 = s.regs.get .rdx ∧ (blobStart s).regs.get .r13 = s.regs.get .rcx := by
  obtain ⟨one, _, two, three⟩ := annotated_regs s
  simpa (config := {decide := true}) [blobStart, readyBlob, prefixed, writtenDomain, Regs.get_set_ne] using
    And.intro one (And.intro two three)

theorem blob_stack (s : Cpu) : (blobStart s).regs.get .rsp = s.regs.get .rsp - 56#64 := by
  simp (config := {decide := true}) [blobStart, readyBlob, prefixed, writtenDomain, annotated, writeMetadata,
    savedArguments, framed, Regs.get_set_ne, Crypto.HMACSHA256.X86_64.entered_frame_stack,
    Crypto.HMACSHA256.X86_64.HmacRoutine.locals, BitVec.sub_sub]

theorem commitment_cursor {s copied : Cpu} (done : CopyResult .blob (blobStart s) copied) :
    (readyCommitment copied).regs.get .rsi = s.regs.get .rdx ∧
    (readyCommitment copied).regs.get .rdi = s.regs.get .rcx + 131128#64 ∧
    (readyCommitment copied).regs.get .rcx = 48#64 := by
  refine ⟨?_, ?_, rfl⟩
  · change copied.regs.get .r12 = _
    rw [done.other .r12 (by decide) (by decide) (by decide)]
    exact (saved_args_at_blob s).2.1
  · change copied.regs.get .rdi = _
    rw [done.destination, (blob_cursor s).2.1, BitVec.add_assoc]
    rfl

private theorem initial_cell {image : Image} {base : Val} (c : Invocation image base) (p : Val)
    (shared : (scope image base c.cpu).shared p) : (blobStart c.cpu).mem.read p = c.cpu.mem.read p := by
  obtain ⟨r, member, hit⟩ := shared
  have wmem : workRegion c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
  have smem : ownedStack c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
  have wv := c.valid _ (List.mem_append_right _ wmem)
  have away : ¬(workRegion c.cpu).Contains p := fun here => c.borrow _ wmem _ member p ⟨here, hit⟩
  have stackAway : ¬(ownedStack c.cpu).Contains p := fun here => c.borrow _ smem _ member p ⟨here, hit⟩
  have delta := caller_outside_delta (workRegion c.cpu) wv p away
  have kept : (byteView (blobStart c.cpu).mem).cells p = (byteView (framed c.cpu).mem).cells p := by
    rw [prefix_memory]
    change 131232 ≤ (p - c.cpu.regs.get .rcx).toNat at delta
    exact writeWords_outside _ _ _ _ _ (by omega)
  rw [← byteView_read, read8_of_cell _ kept, byteView_read]
  exact framed_frame c p stackAway

private theorem commitment_source {image : Image} {base : Val} (c : Invocation image base)
    {copied : Cpu} (done : CopyResult .blob (blobStart c.cpu) copied) (i : Fin 48) :
    copied.mem.read ((commitmentRegion c.cpu).base + BitVec.ofNat 64 i.val) =
      (ByteArray.mk c.commitment.toArray)[i.val]!.toBitVec := by
  let p := (commitmentRegion c.cpu).base + BitVec.ofNat 64 i.val
  have wmem : workRegion c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
  have cmem : commitmentRegion c.cpu ∈ sharedRegions image base c.cpu := by simp [sharedRegions]
  have wv := c.valid _ (List.mem_append_right _ wmem)
  have cv := c.valid _ (List.mem_append_left _ cmem)
  have hit : (commitmentRegion c.cpu).Contains p := caller_region_contains_offset _ cv _ i.isLt
  have outside : ¬(blobWindow c.cpu).Contains p := by
    intro here
    exact c.borrow _ wmem _ cmem p ⟨regionSlice_inside _ _ _ wv (by change _ ≤ 131232; decide) _ here, hit⟩
  have delta := caller_outside_delta (blobWindow c.cpu)
    (regionSlice_valid _ _ _ wv (by change _ ≤ 131232; decide)) p outside
  have copyFrame : copied.mem.read p = (blobStart c.cpu).mem.read p := by
    apply done.frame
    rw [(blob_cursor c.cpu).2.1]
    exact delta
  rw [copyFrame, initial_cell c p ⟨_, cmem, hit⟩]
  exact c.commitmentBytes i

theorem copied_workspace_frame {image : Image} {base : Val} (c : Invocation image base)
    {copied out : Cpu} (first : CopyResult .blob (blobStart c.cpu) copied)
    (second : CopyResult .commitment (readyCommitment copied) out)
    (p : Val) (outside : ¬(workRegion c.cpu).Contains p) :
    out.mem.read p = (framed c.cpu).mem.read p := by
  have wmem : workRegion c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
  have valid := c.valid _ (List.mem_append_right _ wmem)
  have blobValid := regionSlice_valid (workRegion c.cpu) 56 131072 valid (by change _ ≤ 131232; decide)
  have commitmentValid := regionSlice_valid (workRegion c.cpu) 131128 48 valid (by change _ ≤ 131232; decide)
  have noBlob : ¬(blobWindow c.cpu).Contains p := fun hit =>
    outside (regionSlice_inside _ _ _ valid (by change _ ≤ 131232; decide) _ hit)
  have noCommit : ¬(commitmentWindow c.cpu).Contains p := fun hit =>
    outside (regionSlice_inside _ _ _ valid (by change _ ≤ 131232; decide) _ hit)
  have l := blob_cursor c.cpu
  have r := commitment_cursor first
  rw [second.frame p (by rw [r.2.1]; exact caller_outside_delta _ commitmentValid p noCommit)]
  change copied.mem.read p = _
  rw [first.frame p (by rw [l.2.1]; exact caller_outside_delta _ blobValid p noBlob)]
  rw [← byteView_read, ← byteView_read]
  apply read8_of_cell
  rw [prefix_memory]
  have far := caller_outside_delta (workRegion c.cpu) valid _ outside
  change 131232 ≤ (p - c.cpu.regs.get .rcx).toNat at far
  exact writeWords_outside _ _ _ _ _ (by omega)

private theorem prefix_byte_checked :
    ∀ i : Fin 32, (prefixWord ((24 + i.val) / 8)).extractLsb' (8 * ((24 + i.val) % 8)) 8 =
      transcriptPrefix[i.val]!.toBitVec := by decide +kernel

theorem workspace_encoded {image : Image} {base : Val} (c : Invocation image base)
    {copied out : Cpu} (blobDone : CopyResult .blob (blobStart c.cpu) copied)
    (commitmentDone : CopyResult .commitment (readyCommitment copied) out) :
    EncodedByteList (byteView out.mem) (c.cpu.regs.get .rcx) (message c.blob c.commitment) := by
  let dst := c.cpu.regs.get .rcx
  let wb := workRegion c.cpu
  have wmem : wb ∈ exclusiveRegions c.cpu := by simp [wb, exclusiveRegions]
  have wv := c.valid wb (List.mem_append_right _ wmem)
  have bv := regionSlice_valid wb 56 131072 wv (by change _ ≤ 131232; decide)
  have cv := regionSlice_valid wb 131128 48 wv (by change _ ≤ 131232; decide)
  have headerValid := regionSlice_valid wb 0 56 wv (by change _ ≤ 131232; decide)
  have hdrBlob := regionSlices_disjoint wb 0 56 56 131072 wv (by decide) (by change _ ≤ 131232; decide)
  have hdrCommitment := regionSlices_disjoint wb 0 56 131128 48 wv (by decide) (by change _ ≤ 131232; decide)
  have disjoint := regionSlices_disjoint wb 56 131072 131128 48 wv (by decide) (by change _ ≤ 131232; decide)
  have cursors := commitment_cursor blobDone
  have headerCell (i : Nat) (inside : i < 56) :
      out.mem.read (dst + BitVec.ofNat 64 i) = (blobStart c.cpu).mem.read (dst + BitVec.ofNat 64 i) := by
    let p := dst + BitVec.ofNat 64 i
    have seen : (regionSlice wb 0 56).Contains p := by
      have rel : (regionSlice wb 0 56).base = dst := by dsimp [regionSlice, wb, workRegion, workspace, dst]; simp
      change (regionSlice wb 0 56).Contains (dst + BitVec.ofNat 64 i)
      rw [← rel]
      exact caller_region_contains_offset _ headerValid _ inside
    have noCommit : ¬(commitmentWindow c.cpu).Contains p := fun h => hdrCommitment p ⟨seen, h⟩
    have noBlob : ¬(blobWindow c.cpu).Contains p := fun h => hdrBlob p ⟨seen, h⟩
    change out.mem.read p = _
    rw [commitmentDone.frame p (by rw [cursors.2.1]; exact caller_outside_delta _ cv p noCommit)]
    change copied.mem.read p = _
    exact blobDone.frame p (by rw [(blob_cursor c.cpu).2.1]; exact caller_outside_delta _ bv p noBlob)
  have headerWord (i : Fin 3) :
      (byteView out.mem).read64 (dst + BitVec.ofNat 64 (8 * i.val)) = prefixWord i.val := by
    rw [← Crypto.X86_64.byteView_read64]
    apply Eq.trans (word_frame _ (blobStart c.cpu).mem _ ?_)
    · rw [Crypto.X86_64.byteView_read64, prefix_memory]
      exact writeWords_word _ _ _ _ _ (by have := i.isLt; omega) (by decide)
    · intro j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact headerCell _ (by have := i.isLt; omega)
  refine encoded_workspace _ dst c.blob c.commitment ?_ ?_ ?_ ?_ ?_ ?_
  · simpa [prefixWord] using headerWord 0
  · exact headerWord 1
  · exact headerWord 2
  · intro i
    rw [byteView_read, BitVec.add_assoc, ← show BitVec.ofNat 64 24 = 24#64 from rfl, ← BitVec.ofNat_add]
    rw [headerCell _ (by have := i.isLt; omega), ← byteView_read, prefix_memory]
    let j := (24 + i.val) / 8
    let k : Fin 8 := ⟨(24 + i.val) % 8, by omega⟩
    have split : 8 * j + k.val = 24 + i.val := by simp [j, k, Nat.div_add_mod]
    have byte := writeWords_byte (byteView (framed c.cpu).mem) dst prefixWord 7
      j k (by dsimp [j]; have := i.isLt; omega) (by decide)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, split] at byte
    rw [byte]
    exact prefix_byte_checked i
  · intro i
    let p := dst + 56#64 + BitVec.ofNat 64 i.val
    have inBlob : (blobWindow c.cpu).Contains p := caller_region_contains_offset _ bv _ i.isLt
    have outside : ¬(commitmentWindow c.cpu).Contains p := fun h => disjoint p ⟨inBlob, h⟩
    rw [byteView_read]
    change out.mem.read p = _
    rw [commitmentDone.frame p (by rw [cursors.2.1]; exact caller_outside_delta _ cv p outside)]
    change copied.mem.read p = _
    change copied.mem.read p = (ByteArray.mk c.blob.toArray)[i.val]!.toBitVec
    rw [show p = (blobStart c.cpu).regs.get .rdi + BitVec.ofNat 64 i.val from
      congrArg (· + BitVec.ofNat 64 i.val) (blob_cursor c.cpu).2.1.symm]
    rw [blobDone.bytes i.val i.isLt, (blob_cursor c.cpu).1]
    have bm : blobRegion c.cpu ∈ sharedRegions image base c.cpu := by simp [sharedRegions]
    have valid := c.valid _ (List.mem_append_left _ bm)
    exact (initial_cell c _ ⟨_, bm, caller_region_contains_offset _ valid _ i.isLt⟩).trans (c.blobBytes i)
  · intro i
    rw [byteView_read, ← cursors.2.1, commitmentDone.bytes i.val i.isLt, cursors.1]
    exact commitment_source c blobDone i

end Crypto.Kzg.Challenge.X86_64
