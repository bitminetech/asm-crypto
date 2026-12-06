import Proofs.KzgChallenge.ARMPrepare

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.Challenge.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_inside regionSlice_valid
  outside_span_of_offset regionSlices_disjoint copy_offset_distance)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords writeWords_canRead writeWords_canWrite writeWords_outside
  writeWords_word writeWords_byte read64_byte read64_eq_of_cells)

attribute [local irreducible] copyBlocks

def committed (s : State) : State := runDecoded copyCommitment s

private theorem workspaceMember (s : State) : workRegion s ∈ exclusiveRegions s := by simp [exclusiveRegions]

private theorem commitmentMember (image : Image) (base : Word) (s : State) :
    commitmentRegion s ∈ sharedRegions image base s := by simp [sharedRegions]

theorem metadata_canRead (s : State) (p : Word) (n : Nat) (can : s.mem.canRead p n = true) :
    (blobStart s).mem.canRead p n = true := by
  change (domainMem (annotated s)).canRead p n = true
  unfold domainMem
  apply canRead_write64
  apply canRead_write64
  apply canRead_write64
  apply canRead_write64
  change (metadataMem (framed s)).canRead p n = true
  exact writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ can)

theorem metadata_canWrite (s : State) (p : Word) (n : Nat) :
    (blobStart s).mem.canWrite p n = s.mem.canWrite p n := by
  change (domainMem (annotated s)).canWrite p n = s.mem.canWrite p n
  simp only [domainMem, canWrite_write64]
  change (metadataMem (framed s)).canWrite p n = _
  unfold metadataMem
  rw [writeWords_canWrite]
  change (frameMem s 96#64).canWrite p n = s.mem.canWrite p n
  exact writeWords_canWrite _ _ _ _ _ _

theorem blob_end_regs {image : Image} {base : Word} (c : Invocation image base) (outBlob : State)
    (copied : BlobCopyPrefix (blobStart c.cpu) outBlob 8192 8192) :
    outBlob.readReg64 .x10 = c.cpu.readReg64 .x3 + 131128#64 ∧
      outBlob.readReg64 .x19 = c.cpu.readReg64 .x0 ∧
      outBlob.readReg64 .x21 = c.cpu.readReg64 .x2 ∧
      outBlob.readReg64 .x22 = c.cpu.readReg64 .x3 := by
  have m := copied
  have a := blob_start_regs c.cpu
  refine ⟨?_, (m.other .x19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans a.2.2.2.1,
    (m.other .x21 (by decide) (by decide) (by decide) (by decide) (by decide)).trans a.2.2.2.2.2.1,
    (m.other .x22 (by decide) (by decide) (by decide) (by decide) (by decide)).trans a.2.2.2.2.2.2⟩
  rw [m.dest, a.2.1, BitVec.add_assoc]
  rfl

private theorem memcpy_disjoint {image : Image} {base : Word} (c : Invocation image base)
    (off bytes : Nat) (fit : off + bytes ≤ 131232) :
    (commitmentRegion c.cpu).Disjoint (regionSlice (workRegion c.cpu) off bytes) := by
  intro p hits
  exact c.borrow (workRegion c.cpu) (workspaceMember c.cpu) (commitmentRegion c.cpu)
    (commitmentMember image base c.cpu) p
    ⟨regionSlice_inside _ _ _ (c.exclusive_valid (workspaceMember c.cpu)) fit _ hits.2, hits.1⟩

theorem commitment_grants {image : Image} {base : Word} (c : Invocation image base) (outBlob : State)
    (copied : BlobCopyPrefix (blobStart c.cpu) outBlob 8192 8192) :
    CommitmentGrants outBlob := by
  have r := blob_end_regs c outBlob copied
  have w := c.exclusive_valid (workspaceMember c.cpu)
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [r.2.2.1, copied.memory]
    exact writeWords_canRead _ _ _ _ _ _ (metadata_canRead _ _ _
      (c.read_shared (commitmentMember image base c.cpu) _ 8
        (by change 8 * i.val + 8 ≤ 48; have := i.isLt; omega)))
  · intro i
    rw [r.1, copied.memory, writeWords_canWrite, metadata_canWrite, BitVec.add_assoc,
      ← show BitVec.ofNat 64 131128 = 131128#64 from rfl, ← BitVec.ofNat_add]
    exact c.write_exclusive (workspaceMember c.cpu) _ 8 (by change _ ≤ 131232; have := i.isLt; omega)
  · intro i
    rw [r.1, r.2.2.1]
    let destination := regionSlice (workRegion c.cpu) 131128 48
    let source := (commitmentRegion c.cpu).base + BitVec.ofNat 64 i.val
    have hit : (commitmentRegion c.cpu).Contains source :=
      caller_region_contains_offset _ (c.shared_valid (commitmentMember image base c.cpu)) _ i.isLt
    exact caller_outside_delta destination (regionSlice_valid _ _ _ w (by change _ ≤ 131232; decide))
      source (fun here => memcpy_disjoint c _ _ (by decide) source ⟨hit, here⟩)

theorem commitment_post {image : Image} {base : Word} (c : Invocation image base) (outBlob : State)
    (copied : BlobCopyPrefix (blobStart c.cpu) outBlob 8192 8192) :
    let before := outBlob
    let out := committed outBlob
    out.pc = before.pc + 24#64 ∧
      out.mem = writeWords before.mem (before.readReg64 .x10) (commitmentWord before) 6 ∧
      out.sp = before.sp ∧ out.status = before.status ∧
      ∀ r : Arm64.Reg, r ≠ .x13 → r ≠ .x14 → out.readReg64 r = before.readReg64 r :=
  commitment_effect outBlob (commitment_grants c outBlob copied)

private theorem initial_input_cell {image : Image} {base : Word} (c : Invocation image base)
    (p : Word) (h : (scope image base c.cpu).shared p) : (blobStart c.cpu).mem.cells p = c.cpu.mem.cells p := by
  obtain ⟨r, member, hit⟩ := h
  have workAway := caller_outside_delta (workRegion c.cpu) (c.exclusive_valid (workspaceMember c.cpu)) p
    (fun here => c.borrow _ (workspaceMember c.cpu) r member p ⟨here, hit⟩)
  have frameAway := caller_outside_delta (frame c.cpu) (c.exclusive_valid (by simp [exclusiveRegions])) p
    (fun here => c.borrow _ (by simp [exclusiveRegions]) r member p ⟨here, hit⟩)
  change 131232 ≤ (p - c.cpu.readReg64 .x3).toNat at workAway
  change 512 ≤ (p - (frame c.cpu).base).toNat at frameAway
  have away (off : Nat) (fits : off + 8 ≤ 131232) :
      8 ≤ (p - (c.cpu.readReg64 .x3 + BitVec.ofNat 64 off)).toNat := by
    rw [copy_offset_distance p (c.cpu.readReg64 .x3) off (by omega)]
    omega
  change (domainMem (annotated c.cpu)).cells p = c.cpu.mem.cells p
  unfold domainMem
  change (((((annotated c.cpu).mem.write64 _ _).write64 _ _).write64 _ _).write64 _ _).cells p = _
  have reg : (annotated c.cpu).readReg64 .x22 = c.cpu.readReg64 .x3 := rfl
  rw [reg, write64_cells_outside _ _ _ _ (away 48 (by decide)),
    write64_cells_outside _ _ _ _ (away 40 (by decide)), write64_cells_outside _ _ _ _ (away 32 (by decide)),
    write64_cells_outside _ _ _ _ (away 24 (by decide))]
  change (metadataMem (framed c.cpu)).cells p = _
  have headerRead : 8 * 3 ≤ (p - (framed c.cpu).readReg64 .x3).toNat := by
    change 24 ≤ (p - c.cpu.readReg64 .x3).toNat
    omega
  rw [show (metadataMem (framed c.cpu)).cells p = (framed c.cpu).mem.cells p from
    writeWords_outside _ _ _ _ _ headerRead]
  change (frameMem c.cpu 96#64).cells p = c.cpu.mem.cells p
  apply writeWords_outside
  have saved : c.cpu.sp - 96#64 = (frame c.cpu).base + 416#64 := by
    change c.cpu.sp - 96#64 = c.cpu.sp - 512#64 + 416#64
    bv_omega
  rw [saved, copy_offset_distance p (frame c.cpu).base 416 (by omega)]
  omega

theorem blob_bytes_copied {image : Image} {base : Word} (c : Invocation image base) (outBlob : State)
    (copied : BlobCopyPrefix (blobStart c.cpu) outBlob 8192 8192)
    (i : Fin 131072) :
    outBlob.mem.read8 (c.cpu.readReg64 .x3 + 56#64 + BitVec.ofNat 64 i.val) =
      (ByteArray.mk c.blob.toArray)[i.val]!.toBitVec := by
  let j := i.val / 8
  let k : Fin 8 := ⟨i.val % 8, by omega⟩
  have splitIndex : 8 * j + k.val = i.val := by dsimp [j, k]; omega
  have byte := writeWords_byte (blobStart c.cpu).mem ((blobStart c.cpu).readReg64 .x10) (blobWord (blobStart c.cpu))
    (2 * 8192) j k (by dsimp [j]; have := i.isLt; omega) (by decide)
  rw [blobWord, read64_byte, BitVec.add_assoc, ← BitVec.ofNat_add, splitIndex,
    BitVec.add_assoc, ← BitVec.ofNat_add, splitIndex,
    (blob_start_regs c.cpu).2.1, (blob_start_regs c.cpu).1] at byte
  rw [copied.memory, (blob_start_regs c.cpu).2.1, byte]
  unfold Arm64.Memory.read8
  have member : blobRegion c.cpu ∈ sharedRegions image base c.cpu := by simp [sharedRegions]
  have source : (blobRegion c.cpu).Contains (c.cpu.readReg64 .x1 + BitVec.ofNat 64 i.val) :=
    caller_region_contains_offset _ (c.shared_valid member) _ i.isLt
  rw [initial_input_cell c (c.cpu.readReg64 .x1 + BitVec.ofNat 64 i.val) ⟨_, member, source⟩]
  exact c.blobBytes i

private def headerWord : Nat → Word
  | 0 => 131200
  | 1 => 24
  | 2 => 131152
  | 3 => 0x4556424f4c425346
  | 4 => 0x5f31565f59464952
  | 5 => 0
  | _ => 0x0010000000000000

private theorem first_header_words (m : Arm64.Memory) (p : Word) :
    writeWords m p metadataWord 3 = writeWords m p headerWord 3 := rfl

private theorem last_header_words (m : Arm64.Memory) (p : Word) :
    ((((writeWords m p headerWord 3).write64 (p + 24#64) 0x4556424f4c425346#64).write64
       (p + 32#64) 0x5f31565f59464952#64).write64 (p + 40#64) 0#64).write64
       (p + 48#64) 0x0010000000000000#64 =
      writeWords m p headerWord 7 := rfl

theorem headerMem (s : State) :
    (blobStart s).mem = writeWords (frameMem s 96#64) (s.readReg64 .x3) headerWord 7 := by
  have ptr : (framed s).readReg64 .x3 = s.readReg64 .x3 := rfl
  have ptr2 : (annotated s).readReg64 .x22 = s.readReg64 .x3 := rfl
  have shape : (annotated s).mem =
      writeWords (framed s).mem ((framed s).readReg64 .x3) metadataWord 3 := rfl
  have memory : (framed s).mem = frameMem s 96#64 := rfl
  have metadata := shape.trans (congrArg₂ (fun m p => writeWords m p metadataWord 3) memory ptr)
  have mid := metadata.trans (first_header_words (frameMem s 96#64) (s.readReg64 .x3))
  have assembled (t : State) (m : Arm64.Memory) (p : Word)
      (mem : t.mem = writeWords m p headerWord 3) (arg : t.readReg64 .x22 = p) :
      domainMem t = writeWords m p headerWord 7 := by
    simp only [domainMem, mem, arg]
    exact last_header_words _ _
  exact assembled (annotated s) (frameMem s 96#64) (s.readReg64 .x3) mid ptr2

private theorem workspace_before_commit {image : Image} {base : Word} (c : Invocation image base) (outBlob : State)
    (copied : BlobCopyPrefix (blobStart c.cpu) outBlob 8192 8192)
    (off : Nat) (within : off < 56) :
    outBlob.mem.cells (c.cpu.readReg64 .x3 + BitVec.ofNat 64 off) =
      (blobStart c.cpu).mem.cells (c.cpu.readReg64 .x3 + BitVec.ofNat 64 off) := by
  rw [copied.memory, (blob_start_regs c.cpu).2.1]
  exact writeWords_outside _ _ _ _ _
    (outside_span_of_offset (c.cpu.readReg64 .x3) off 56 131072 (.inl within) (by decide) (by omega))

private theorem workspace_after_commit {image : Image} {base : Word} (c : Invocation image base) (outBlob : State)
    (copied : BlobCopyPrefix (blobStart c.cpu) outBlob 8192 8192)
    (off : Nat) (within : off < 131128) :
    (committed outBlob).mem.cells (c.cpu.readReg64 .x3 + BitVec.ofNat 64 off) =
      outBlob.mem.cells (c.cpu.readReg64 .x3 + BitVec.ofNat 64 off) := by
  rw [(commitment_post c outBlob copied).2.1, (blob_end_regs c outBlob copied).1]
  exact writeWords_outside _ _ _ _ _
    (outside_span_of_offset (c.cpu.readReg64 .x3) off 131128 48 (.inl within) (by decide) (by omega))

private theorem commitment_intact {image : Image} {base : Word} (c : Invocation image base) (outBlob : State)
    (copied : BlobCopyPrefix (blobStart c.cpu) outBlob 8192 8192)
    (i : Fin 48) :
    outBlob.mem.read8 (c.cpu.readReg64 .x2 + BitVec.ofNat 64 i.val) =
      (ByteArray.mk c.commitment.toArray)[i.val]!.toBitVec := by
  let p := c.cpu.readReg64 .x2 + BitVec.ofNat 64 i.val
  let dst := regionSlice (workRegion c.cpu) 56 131072
  have hit : (commitmentRegion c.cpu).Contains p :=
    caller_region_contains_offset _ (c.shared_valid (commitmentMember image base c.cpu)) _ i.isLt
  have disjoint := memcpy_disjoint c 56 131072 (by decide) p
  have outside := caller_outside_delta dst
    (regionSlice_valid _ _ _ (c.exclusive_valid (workspaceMember c.cpu)) (by change _ ≤ 131232; decide))
    p (fun held => disjoint ⟨hit, held⟩)
  unfold Arm64.Memory.read8
  rw [copied.memory, (blob_start_regs c.cpu).2.1,
    writeWords_outside _ _ _ _ _ outside,
    initial_input_cell c p ⟨_, commitmentMember image base c.cpu, hit⟩]
  exact c.commitmentBytes i

private theorem commitment_payload {image : Image} {base : Word} (c : Invocation image base) (outBlob : State)
    (copied : BlobCopyPrefix (blobStart c.cpu) outBlob 8192 8192)
    (i : Fin 48) :
    (committed outBlob).mem.read8 (c.cpu.readReg64 .x3 + 131128#64 + BitVec.ofNat 64 i.val) =
      (ByteArray.mk c.commitment.toArray)[i.val]!.toBitVec := by
  let j := i.val / 8
  let k : Fin 8 := ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩
  have ix : 8 * j + k.val = i.val := by dsimp [j, k]; omega
  rw [(commitment_post c outBlob copied).2.1]
  have read := writeWords_byte outBlob.mem (outBlob.readReg64 .x10)
    (commitmentWord outBlob) 6 j k (by dsimp [j]; have := i.isLt; omega) (by decide)
  have commit := commitment_intact c outBlob copied i
  have dest := (blob_end_regs c outBlob copied).1
  have src := (blob_end_regs c outBlob copied).2.2.1
  rw [commitmentWord, read64_byte, BitVec.add_assoc, ← BitVec.ofNat_add, ix,
    BitVec.add_assoc, ← BitVec.ofNat_add, ix, dest, src, commit] at read
  change (writeWords outBlob.mem (outBlob.readReg64 .x10) (commitmentWord outBlob) 6).read8
      (c.cpu.readReg64 .x3 + 131128#64 + BitVec.ofNat 64 i.val) = _
  rw [dest]
  exact read

private theorem header_unchanged {image : Image} {base : Word} (c : Invocation image base) (outBlob : State)
    (copied : BlobCopyPrefix (blobStart c.cpu) outBlob 8192 8192)
    (off : Nat) (bound : off + 8 ≤ 56) :
    (committed outBlob).mem.read64 (c.cpu.readReg64 .x3 + BitVec.ofNat 64 off) =
      (blobStart c.cpu).mem.read64 (c.cpu.readReg64 .x3 + BitVec.ofNat 64 off) := by
  apply read64_eq_of_cells
  intro b
  rw [BitVec.add_assoc, ← BitVec.ofNat_add,
    workspace_after_commit c outBlob copied _ (by have := b.isLt; omega),
    workspace_before_commit c outBlob copied _ (by have := b.isLt; omega)]

theorem transcript_encoded {image : Image} {base : Word} (c : Invocation image base) (outBlob : State)
    (copied : BlobCopyPrefix (blobStart c.cpu) outBlob 8192 8192) :
    EncodedByteList (committed outBlob).mem (c.cpu.readReg64 .x3) (message c.blob c.commitment) := by
  have headerRead (i : Nat) (hi : i < 7) :
      (committed outBlob).mem.read64 (c.cpu.readReg64 .x3 + BitVec.ofNat 64 (8 * i)) = headerWord i := by
    rw [header_unchanged c outBlob copied (8 * i) (by omega), headerMem]
    exact writeWords_word _ _ _ _ _ hi (by decide)
  apply encoded_workspace
  · simpa using headerRead 0 (by decide)
  · exact headerRead 1 (by decide)
  · exact headerRead 2 (by decide)
  · intro i
    let j := i.val / 8
    let b : Fin 8 := ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩
    have hIndex : 8 * (j + 3) + b.val = 24 + i.val := by dsimp [j, b]; omega
    have got := congrArg (fun x : Word => x.extractLsb' (8 * b.val) 8)
      (headerRead (j + 3) (by dsimp [j]; have := i.isLt; omega))
    dsimp only at got
    rw [read64_byte, BitVec.add_assoc, ← BitVec.ofNat_add, hIndex, BitVec.ofNat_add,
      ← BitVec.add_assoc] at got
    have bytes : ∀ k : Fin 32,
        (headerWord (k.val / 8 + 3)).extractLsb' (8 * (k.val % 8)) 8 =
          transcriptPrefix[k.val]!.toBitVec := by decide +kernel
    exact got.trans (bytes i)
  · intro i
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 56 = 56#64 from rfl, ← BitVec.ofNat_add]
    unfold Arm64.Memory.read8
    rw [workspace_after_commit c outBlob copied _ (by have := i.isLt; omega)]
    have copied := blob_bytes_copied c outBlob copied i
    unfold Arm64.Memory.read8 at copied
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 56 = 56#64 from rfl, ← BitVec.ofNat_add] at copied
    exact copied
  · exact commitment_payload c outBlob copied

theorem committed_frame {image : Image} {base : Word} (c : Invocation image base)
    (outBlob : State) (copied : BlobCopyPrefix (blobStart c.cpu) outBlob 8192 8192)
    (p : Word) (outside : ¬(workRegion c.cpu).Contains p) :
    (committed outBlob).mem.cells p = (frameMem c.cpu 96#64).cells p := by
  let work := workRegion c.cpu
  have w := c.exclusive_valid (workspaceMember c.cpu)
  have shifted (off n : Nat) (fits : off + n ≤ 131232) :
      n ≤ (p - (work.base + BitVec.ofNat 64 off)).toNat := by
    let subregion := regionSlice work off n
    exact caller_outside_delta subregion (regionSlice_valid _ _ _ w fits) p
      (fun hit => outside (regionSlice_inside _ _ _ w fits p hit))
  have frame1 : (committed outBlob).mem.cells p = outBlob.mem.cells p := by
    rw [(commitment_post c outBlob copied).2.1, (blob_end_regs c outBlob copied).1]
    exact writeWords_outside _ _ _ _ _ (shifted 131128 48 (by decide))
  have frame2 : outBlob.mem.cells p = (blobStart c.cpu).mem.cells p := by
    rw [copied.memory, (blob_start_regs c.cpu).2.1]
    exact writeWords_outside _ _ _ _ _ (shifted 56 131072 (by decide))
  have frame3 : (blobStart c.cpu).mem.cells p = (frameMem c.cpu 96#64).cells p := by
    rw [headerMem]
    have far := caller_outside_delta work w p outside
    change 131232 ≤ (p - c.cpu.readReg64 .x3).toNat at far
    exact writeWords_outside _ _ _ _ _ (by omega)
  exact frame1.trans (frame2.trans frame3)

end Crypto.Kzg.Challenge.ARM64
