import Proofs.KzgChallenge.ARMPassed
import Proofs.HMACSHA256.ARM64FrameTrace
import Proofs.KzgChallenge.ARMInvocation
import Proofs.KzgChallenge.ARMBlobTrace
import Proofs.KzgChallenge.ARMCommitment

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Crypto.Kzg.Challenge.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice stackRegion)
open Crypto.HMACSHA256.ARM64 (saveCode enteredState enter_code frameMem writeWords_canRead
  writeWords_canWrite writeWords_outside writeWords_byte read64_eq_of_cells read64_byte)

def framed (s : State) : State := enteredState s 96#64
def accepted (s : State) : State := Qualified.passed (framed s)
def annotated (s : State) : State := metadataState (accepted s)
def prefixed (s : State) : State := domainState (annotated s)
def blobStart (s : State) : State := blobArgs (prefixed s)
def blobEnd (s : State) : State := copyBlocks (blobStart s) 8192

theorem framed_stack (s : State) : (framed s).sp = s.sp - 96#64 := rfl

private theorem frame_word_access {image : Image} {base : Word} (c : Invocation image base)
    (i : Fin 12) : c.cpu.mem.canWrite (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  have access := c.write_exclusive (r := frame c.cpu) (by simp [exclusiveRegions])
    (416 + 8 * i.val) 8 (by change 416 + 8 * i.val + 8 ≤ 512; have := i.isLt; omega)
  have saved : (frame c.cpu).base + 416#64 = c.cpu.sp - 96#64 := by
    change c.cpu.sp - 512#64 + 416#64 = _
    bv_omega
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, show BitVec.ofNat 64 416 = 416#64 from rfl, saved] at access
  exact access

private theorem alignment_mask (p : Word) (aligned : p.toNat % 16 = 0) : p &&& 15#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  change (p &&& 15#64).toNat = 0
  rw [BitVec.toNat_and, show (15#64 : Word).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  exact aligned

theorem frame_effect {image : Image} {base : Word} (c : Invocation image base) :
    runDecoded (saveCode 96#64) c.cpu = framed c.cpu := by
  have aligned : c.cpu.spAligned = true := by
    simp [Arm64.State.spAligned, alignment_mask _ c.stackAligned]
  have expected := Crypto.HMACSHA256.stackRegion_aligned c.cpu.sp 96 c.stackAligned
    (by decide) (by have := c.stackAvailable; omega)
  exact enter_code _ _ aligned (alignment_mask _ expected) (frame_word_access c)

theorem frame_observes {image : Image} {base : Word} (c : Invocation image base) :
    Crypto.HMACSHA256.ARM64.decodedEvents (saveCode 96#64) c.cpu =
      Crypto.HMACSHA256.ARM64.frameEnterEvents c.cpu.pc c.cpu.sp 96#64 := by
  have aligned : c.cpu.spAligned = true := by
    simp [Arm64.State.spAligned, alignment_mask _ c.stackAligned]
  have expected := Crypto.HMACSHA256.stackRegion_aligned c.cpu.sp 96 c.stackAligned
    (by decide) (by have := c.stackAvailable; omega)
  exact Crypto.HMACSHA256.ARM64.save_code_events _ _ aligned
    (alignment_mask _ expected) (frame_word_access c)

private theorem framed_read {image : Image} {base : Word} (c : Invocation image base)
    {r : Region} (member : r ∈ sharedRegions image base c.cpu)
    (off bytes : Nat) (fits : off + bytes ≤ r.bytes) :
    (framed c.cpu).mem.canRead (r.base + BitVec.ofNat 64 off) bytes = true :=
  writeWords_canRead _ _ _ _ _ _ (c.read_shared member off bytes fits)

private theorem framed_work_write {image : Image} {base : Word}
    (c : Invocation image base) (off : Nat) (fits : off + 8 ≤ 131232) :
    (framed c.cpu).mem.canWrite ((scratchData c.cpu) + BitVec.ofNat 64 off) 8 = true := by
  change (frameMem c.cpu 96#64).canWrite _ _ = true
  unfold frameMem
  rw [writeWords_canWrite]
  exact c.write_exclusive (r := workRegion c.cpu) (by simp [exclusiveRegions]) off 8 fits

theorem annotated_effect {image : Image} {base : Word} (c : Invocation image base) :
    runDecoded (header.take 11) (accepted c.cpu) = annotated c.cpu := by
  apply metadata_effect
  exact ⟨by simpa using framed_work_write c 0 (by decide),
    framed_work_write c 8 (by decide), framed_work_write c 16 (by decide)⟩

private theorem framed_cell {image : Image} {base : Word} (c : Invocation image base)
    (p : Word) (outside : ¬(frame c.cpu).Contains p) : (framed c.cpu).mem.cells p = c.cpu.mem.cells p := by
  change (frameMem c.cpu 96#64).cells p = _
  apply writeWords_outside
  have valid : (frame c.cpu).Valid := c.exclusive_valid (by simp [exclusiveRegions])
  have delta : 512 ≤ (p - (frame c.cpu).base).toNat :=
    caller_outside_delta (frame c.cpu) valid p outside
  have offset : c.cpu.sp - 96#64 = (frame c.cpu).base + 416#64 := by
    change c.cpu.sp - 96#64 = c.cpu.sp - 512#64 + 416#64
    bv_omega
  rw [offset]
  exact (by
    rw [Crypto.HMACSHA256.copy_offset_distance p (frame c.cpu).base 416 (by omega)]
    omega)

private theorem annotated_word {image : Image} {base : Word}
    (c : Invocation image base) (off : Nat) (inside : off + 8 ≤ 16) :
    (annotated c.cpu).mem.read64 ((domainRegion base).base + BitVec.ofNat 64 off) =
      c.cpu.mem.read64 ((domainRegion base).base + BitVec.ofNat 64 off) := by
  apply read64_eq_of_cells
  intro i
  let p := (domainRegion base).base + BitVec.ofNat 64 off + BitVec.ofNat 64 i.val
  have member : domainRegion base ∈ sharedRegions image base c.cpu := by simp [sharedRegions]
  have valid := c.shared_valid member
  have hit : (domainRegion base).Contains p := by
    dsimp [p]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ valid _ (by have := i.isLt; change off + i.val < 16; omega)
  have outsideWork : ¬(workRegion c.cpu).Contains p := fun hw =>
    c.borrow _ (by simp [exclusiveRegions]) _ member p ⟨hw, hit⟩
  have outsideFrame : ¬(frame c.cpu).Contains p := fun hw =>
    c.borrow _ (by simp [exclusiveRegions]) _ member p ⟨hw, hit⟩
  have outside := caller_outside_delta (workRegion c.cpu) (c.exclusive_valid (by simp [exclusiveRegions]))
    p outsideWork
  change (metadataMem (framed c.cpu)).cells p = c.cpu.mem.cells p
  have far : 8 * 3 ≤ (p - scratchData (framed c.cpu)).toNat := by
    change 24 ≤ (p - (workRegion c.cpu).base).toNat
    change 131232 ≤ _ at outside
    omega
  exact (writeWords_outside _ _ _ _ _ far).trans
    (framed_cell c p outsideFrame)

theorem guard_effect {image : Image} {base : Word} (c : Invocation image base) :
    runDecoded Qualified.checkOps (framed c.cpu) = accepted c.cpu := by
  have member : capacityRegion c.cpu ∈ sharedRegions image base c.cpu := by simp [sharedRegions]
  have readable := framed_read c member 0 8 (by change 8 ≤ 8; decide)
  have same : (framed c.cpu).mem.read64 (c.cpu.readReg64 .x2) =
      c.cpu.mem.read64 (c.cpu.readReg64 .x2) := by
    apply read64_eq_of_cells
    intro j
    apply framed_cell c
    intro hit
    have inside := caller_region_contains_offset _ (c.shared_valid member) j.val j.isLt
    exact c.borrow (frame c.cpu) (by simp [exclusiveRegions]) _ member _ ⟨hit, inside⟩
  apply Qualified.capacity_passed
  · change (framed c.cpu).mem.canRead (capacityRegion c.cpu).base 8 = true
    simpa using readable
  · change 131240 ≤ ((framed c.cpu).mem.read64 (c.cpu.readReg64 .x2)).toNat
    rw [same]
    exact c.enough

theorem prefixed_effect {image : Image} {base : Word} (c : Invocation image base) :
    runDecoded ((header.drop 11).take 5) (annotated c.cpu) = prefixed c.cpu := by
  have p0 : (annotated c.cpu).pc + 0x40f4#64 = (domainRegion base).base := by
    change (c.cpu.pc + 28#64 + 20#64 + 44#64) + 0x40f4#64 = _
    rw [c.pc]
    simp [domainRegion, BitVec.add_assoc]
  have p1 : (annotated c.cpu).pc + 0x40fc#64 = (domainRegion base).base + 8#64 := by
    change (c.cpu.pc + 28#64 + 20#64 + 44#64) + 0x40fc#64 = _
    rw [c.pc]
    simp [domainRegion, BitVec.add_assoc]
  have loaded (off : Nat) (fits : off + 8 ≤ 16) :
      (annotated c.cpu).mem.canRead ((domainRegion base).base + BitVec.ofNat 64 off) 8 = true :=
    writeWords_canRead _ _ _ _ _ _ (framed_read c (r := domainRegion base)
      (by simp [sharedRegions]) off 8 fits)
  have writable (off : Nat) (fits : off + 8 ≤ 131232) :
      (annotated c.cpu).mem.canWrite ((annotated c.cpu).readReg64 .x22 + BitVec.ofNat 64 off) 8 = true := by
    change (metadataMem (framed c.cpu)).canWrite ((scratchData c.cpu) + BitVec.ofNat 64 off) 8 = true
    unfold metadataMem
    rw [writeWords_canWrite]
    exact framed_work_write c off fits
  have z : (domainRegion base).base + BitVec.ofNat 64 0 = (domainRegion base).base := by
    apply BitVec.add_zero
  apply domain_effect
  refine ⟨?_, ?_, ?_, ?_,
    writable 24 (by decide), writable 32 (by decide), writable 40 (by decide), writable 48 (by decide)⟩
  · rw [p0, ← z]
    exact loaded 0 (by decide)
  · rw [p1]
    exact loaded 8 (by decide)
  · rw [p0, ← z, annotated_word c 0 (by decide), z]
    exact c.domainLow
  · rw [p1, annotated_word c 8 (by decide)]
    exact c.domainHigh

theorem entry_effect {image : Image} {base : Word} (c : Invocation image base) :
    runDecoded header (accepted c.cpu) = blobStart c.cpu := by
  have splitHeader : header = header.take 11 ++ (header.drop 11).take 5 ++ header.drop 16 := rfl
  rw [splitHeader, Crypto.Poly1305.ARM64.run_append, Crypto.Poly1305.ARM64.run_append,
    annotated_effect c, prefixed_effect c, blob_args_effect]
  rfl

theorem blob_start_regs (s : State) :
    (blobStart s).readReg64 .x11 = s.readReg64 .x0 ∧
      (blobStart s).readReg64 .x10 = (scratchData s) + 56#64 ∧
      (blobStart s).readReg64 .x12 = 8192#64 ∧
      (blobStart s).readReg64 .x19 = s.readReg64 .x3 ∧
      (blobStart s).readReg64 .x20 = s.readReg64 .x0 ∧
      (blobStart s).readReg64 .x21 = s.readReg64 .x1 ∧
      (blobStart s).readReg64 .x22 = (scratchData s) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem blob_start_pc (s : State) : (blobStart s).pc = s.pc + 124#64 := by
  change s.pc + 28#64 + 20#64 + 44#64 + 20#64 + 12#64 = _
  simp [BitVec.add_assoc]

private theorem work_after_metadata {image : Image} {base : Word} (c : Invocation image base)
    (off : Nat) (fits : off + 8 ≤ 131232) :
    (annotated c.cpu).mem.canWrite ((scratchData c.cpu) + BitVec.ofNat 64 off) 8 = true := by
  change (metadataMem (framed c.cpu)).canWrite _ _ = true
  unfold metadataMem
  rw [writeWords_canWrite]
  exact framed_work_write c off fits

theorem blob_start_grants {image : Image} {base : Word} (c : Invocation image base) :
    BlobCopyGrants (blobStart c.cpu) 8192 := by
  have fitWork : (workRegion c.cpu).Valid := c.exclusive_valid (by simp [exclusiveRegions])
  have fitBlob : (blobRegion c.cpu).Valid := c.shared_valid (by simp [sharedRegions])
  refine ⟨?_, ?_, ?_⟩
  · intro i inside
    rw [(blob_start_regs c.cpu).1]
    change (domainMem (annotated c.cpu)).canRead
      (c.cpu.readReg64 .x0 + BitVec.ofNat 64 (8 * i)) 8 = true
    unfold domainMem
    apply canRead_write64
    apply canRead_write64
    apply canRead_write64
    apply canRead_write64
    change (metadataMem (framed c.cpu)).canRead _ _ = true
    exact writeWords_canRead _ _ _ _ _ _
      (framed_read c (r := blobRegion c.cpu) (by simp [sharedRegions]) _ 8 (by change _ ≤ 131072; omega))
  · intro i inside
    rw [(blob_start_regs c.cpu).2.1, BitVec.add_assoc, ← show BitVec.ofNat 64 56 = 56#64 from rfl,
      ← BitVec.ofNat_add]
    change (domainMem (annotated c.cpu)).canWrite
      ((scratchData c.cpu) + BitVec.ofNat 64 (56 + 8 * i)) 8 = true
    simp only [domainMem, canWrite_write64]
    exact work_after_metadata c _ (by omega)
  · intro i inside
    rw [(blob_start_regs c.cpu).1, (blob_start_regs c.cpu).2.1]
    let src := (blobRegion c.cpu).base + BitVec.ofNat 64 i
    let dst := regionSlice (workRegion c.cpu) 56 131072
    have hit : (blobRegion c.cpu).Contains src := caller_region_contains_offset _ fitBlob _ inside
    have noAlias : ¬dst.Contains src := fun hd =>
      c.borrow _ (by simp [exclusiveRegions]) _ (by simp [sharedRegions]) src
        ⟨Crypto.HMACSHA256.regionSlice_inside _ _ _ fitWork (by change 56 + 131072 ≤ 131232; decide) _ hd, hit⟩
    exact caller_outside_delta dst
      (Crypto.HMACSHA256.regionSlice_valid _ _ _ fitWork (by change 56 + 131072 ≤ 131232; decide)) src noAlias

theorem blob_end_point {image : Image} {base : Word} (c : Invocation image base) :
    BlobCopyPrefix (blobStart c.cpu) (blobEnd c.cpu) 8192 8192 :=
  blob_copy_prefix _ _ _ (by decide) (by decide) (by decide)
    (blob_start_regs c.cpu).2.2.1 (blob_start_grants c)

end Crypto.Kzg.Challenge.ARM64
