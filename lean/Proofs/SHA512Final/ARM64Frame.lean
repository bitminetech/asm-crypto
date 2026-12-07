import Proofs.SHA512Final.ARM64Digest
import Proofs.SHA512OneShot.LengthOctets

namespace Crypto.SHA512Final.ARM64

open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset caller_region_read runDecoded)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedPath)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (frameMem read64_eq_of_cells savedRegister writeWords
  writeWords_canRead writeWords_outside writeWords_word)
open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.SHA512Final (Input)
open Crypto.SHA512Block.ARM64
open Crypto.SHA512Blocks.ARM64 (Subcall returned)
open Crypto.SHA512Blocks.ARM64.Caller
open Crypto.SHA512OneShot (encodedLength_outside)
open Crypto.SHA512OneShot.ARM64 (padBlock padBlock_result padBranch_effect clearIndex clearPrefix_effect length_effect)

private theorem selected_frame {base s input} (entry : BorrowEntry base s input) (p : Word)
    (pad : 128 ≤ (p - (s.readReg64 .x0 + 72#64)).toNat) :
    (selected s input).mem.cells p = (frameMem s 96#64).cells p := by
  let started := finalStarted s
  let padded := padBlock started (input.count.toNat % 128)
  have start := opening_replays entry.toOpeningEntry
  have effect := padBlock_result started input.count start.grants
  have branch := padBranch_effect padded input.count effect.storedCount
  have before : started.mem = frameMem s 96#64 :=
    (finalArgs_effect (finalSaved s)).memory.trans
      (seedFrame_enter .finalize s (frameGrants entry.toOpeningEntry)).memory
  exact (congrArg (fun m : Arm64.Memory => m.cells p) branch.memory).trans
    ((effect.outside p (by rw [start.buffer]; exact pad)).trans
      (congrArg (fun m : Arm64.Memory => m.cells p) before))

private theorem block_frame {base s t} (site : BlocksSite base s t) (admitted : Subcall t 1#64)
    (p : Word) (work : 640 ≤ (p - (s.sp - 736#64)).toNat)
    (hash : 64 ≤ (p - s.readReg64 .x0).toNat) :
    (returned t 1).mem.cells p = t.mem.cells p := by
  apply blocksFrame t admitted
  · rw [site.stack, BitVec.sub_sub]
    exact work
  · change 64 ≤ (p - t.readReg64 .x0).toNat
    rw [site.context]
    exact hash

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem before_length_frame {base s input} (entry : BorrowEntry base s input)
    (source : TailLoaded s input) (p : Word)
    (work : 640 ≤ (p - (s.sp - 736#64)).toNat)
    (hash : 64 ≤ (p - s.readReg64 .x0).toNat) (pad : 128 ≤ (p - (s.readReg64 .x0 + 72#64)).toNat) :
    (beforeLength s input.count).mem.cells p = (selected s input).mem.cells p := by
  let chosen := selected s input
  by_cases short : input.count.toNat % 128 < 112
  · exact congrArg (fun u : Arm64.State => u.mem.cells p) (show beforeLength s input.count = chosen from if_pos short)
  · have long := Nat.le_of_not_gt short
    let next := extraEntry chosen
    let old := afterExtra s input
    let indexed := runDecoded clearIndex old
    have selection := padding_replays entry.toOpeningEntry source
    obtain ⟨site, admitted⟩ := extra_borrow entry source long
    have position := selection.pc.trans (congrArg ((base + 464#64) + ·) (if_neg short))
    have effect := extraEntry_effect chosen position
    have clear := (before_length_replays entry source).2 long
    have zeros := clearPrefix_effect indexed (indexEffects old).2.1 (clearReady old clear) 14 (by decide)
    have buffer : old.readReg64 .x21 = s.readReg64 .x0 + 72#64 :=
      (admitted.result.registers.regs 21 (by decide)).trans
        ((show next.readReg64 .x21 = chosen.readReg64 .x21 from rfl).trans selection.buffer)
    have same := show beforeLength s input.count = clearExtraBuffer old from if_neg short
    have clearMem : (clearExtraBuffer old).mem = writeWords old.mem (s.readReg64 .x0 + 72#64)
        (fun _ => 0#64) 14 :=
      zeros.memory.trans (congrArg₂ (fun m q => writeWords m q (fun _ => 0#64) 14)
        (indexEffects old).1 ((indexEffects old).2.2.trans buffer))
    have stayed := congrArg (fun v : Arm64.State => v.mem.cells p) (show old = returned next 1 from rfl)
    have compressed : (returned next 1).mem.cells p = next.mem.cells p :=
      block_frame (t := next) site admitted p work hash
    have dispatched := congrArg (fun m : Arm64.Memory => m.cells p) effect.memory
    have untouched := writeWords_outside old.mem (s.readReg64 .x0 + 72#64) (fun _ => 0#64) 14 p ((by decide : 112 ≤ 128).trans pad)
    calc
      (beforeLength s input.count).mem.cells p = (clearExtraBuffer old).mem.cells p :=
        congrArg (fun v : Arm64.State => v.mem.cells p) same
      _ = (writeWords old.mem (s.readReg64 .x0 + 72#64) (fun _ => 0#64) 14).cells p :=
        congrArg (fun m : Arm64.Memory => m.cells p) clearMem
      _ = old.mem.cells p := untouched
      _ = (returned next 1).mem.cells p := stayed
      _ = next.mem.cells p := compressed
      _ = chosen.mem.cells p := dispatched

private theorem lengthOffset (p buffer : Word) (outside : 128 ≤ (p - buffer).toNat) :
    16 ≤ (p - (buffer + 112#64)).toNat := by
  rw [← BitVec.sub_sub]
  have gap : 112 ≤ (p - buffer).toNat := (by decide : 112 ≤ 128).trans outside
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact gap)]
  change 16 ≤ (p - buffer).toNat - 112
  omega

private theorem returningShape (s : Arm64.State) :
    (finalReturning s).mem = s.mem ∧ (finalReturning s).sp = s.sp ∧
      (finalReturning s).status = s.status := ⟨rfl, rfl, rfl⟩

private theorem resetMem (s : Arm64.State) : (runDecoded digestReset s).mem = s.mem := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem final_frame {base s input} (entry : OutputEntry base s input)
    (source : TailLoaded s input) (p : Word)
    (work : 640 ≤ (p - (s.sp - 736#64)).toNat)
    (hash : 64 ≤ (p - s.readReg64 .x0).toNat)
    (pad : 128 ≤ (p - (s.readReg64 .x0 + 72#64)).toNat)
    (out : 64 ≤ (p - s.readReg64 .x1).toNat) :
    (finalReturning (finalOutput s input.count)).mem.cells p = (frameMem s 96#64).cells p := by
  let len := beforeLength s input.count
  let padded := paddedFinal s input.count
  let next := lastEntry s input
  let digest := digestSite s input
  let written := finalOutput s input.count
  let ready := finalReturning written
  have length := length_state entry.toBorrowEntry source
  have preparation := preparation_grants entry.toBorrowEntry source
  obtain ⟨_, padPC, _, _⟩ := finalPreparation_replays s preparation entry.pc entry.text entry.live
  obtain ⟨site, admitted⟩ := last_block entry.toBorrowEntry source
  have effect := shortEntry_effect padded padPC
  have loop := digest_site entry source
  have lengthRun := length_effect len input.count preparation.encode
  have encoded : padded.mem =
      Crypto.SHA512OneShot.encodedLengthMemory len.mem (len.readReg64 .x21 + 112#64) input.count := by
    refine lengthRun.memory.trans ?_
    simp only [Crypto.SHA512OneShot.encodedLengthMemory, BitVec.add_assoc]
    rfl
  have lengthMem : padded.mem.cells p = len.mem.cells p :=
    (congrArg (fun m : Arm64.Memory => m.cells p) encoded).trans
      (encodedLength_outside len.mem (len.readReg64 .x21 + 112#64) input.count p
        (by rw [length.buffer]; exact lengthOffset p _ pad))
  have compressed : (returned next 1).mem.cells p = next.mem.cells p :=
      block_frame (t := next) site admitted p work hash
  have copied : next.mem.cells p = padded.mem.cells p :=
    congrArg (fun m : Arm64.Memory => m.cells p) effect.memory
  have digestMem : digest.mem.cells p = (returned next 1).mem.cells p :=
    congrArg (fun m : Arm64.Memory => m.cells p) (resetMem (shortReturned padded))
  have store := emitDigest_effect digest loop.grant 8 (by decide)
  have kept : written.mem.cells p = digest.mem.cells p :=
    (congrArg (fun m : Arm64.Memory => m.cells p) store.memory).trans
      (writeWords_outside digest.mem (digest.readReg64 .x20) (serializedWord digest) 8 p
        (by rw [loop.output]; exact out))
  have before := before_length_frame entry.toBorrowEntry source p work hash pad
  have start := selected_frame entry.toBorrowEntry p pad
  have finish : ready.mem.cells p = written.mem.cells p :=
    congrArg (fun m : Arm64.Memory => m.cells p) (returningShape written).1
  calc
    ready.mem.cells p = written.mem.cells p := finish
    _ = digest.mem.cells p := kept
    _ = (returned next 1).mem.cells p := digestMem
    _ = next.mem.cells p := compressed
    _ = padded.mem.cells p := copied
    _ = len.mem.cells p := lengthMem
    _ = (selected s input).mem.cells p := before
    _ = (frameMem s 96#64).cells p := start

private theorem stackDistance (s : Arm64.State) (j : Nat) (fit : j < 96) :
    640 ≤ (s.sp - 96#64 + BitVec.ofNat 64 j - (s.sp - 736#64)).toNat := by
  have gap (sp k : Word) : sp - 96#64 + k - (sp - 736#64) = 640#64 + k := by bv_omega
  rw [gap, ← show BitVec.ofNat 64 640 = 640#64 from rfl, ← BitVec.ofNat_add,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 640 + j < 2 ^ 64)]
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem final_return_grants {base s input} (entry : OutputEntry base s input)
    (source : TailLoaded s input) :
    SeedFrameReturn .finalize s (finalReturning (finalOutput s input.count)) := by
  let digest := digestSite s input
  let written := finalOutput s input.count
  let ready := finalReturning written
  have loop := digest_site entry source
  have store := emitDigest_effect digest loop.grant 8 (by decide)
  have fixed := returningShape written
  have frame := frameGrants entry.toOpeningEntry
  refine ⟨frame.bottom, ?_, ?_, ?_, fixed.2.2.trans (store.status.trans (loop.live.trans entry.live.symm))⟩
  · exact fixed.2.1.trans (store.stack.trans ((loop.stack).trans (BitVec.sub_zero _).symm))
  · intro i
    have contents : ready.mem = _ := fixed.1.trans store.memory
    rw [contents]
    apply writeWords_canRead
    obtain ⟨_, path⟩ := loop.path
    have slot : s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val) =
        (stackRegion s).base + BitVec.ofNat 64 (640 + 8 * i.val) := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      change s.sp - 96#64 + _ = s.sp - 736#64 + 640#64 + _
      bv_omega
    rw [slot]
    exact path.keepsReadable _ _ (caller_region_read s.mem (stackRegion s) entry.stackValid entry.stackRead
      _ 8 (by change 640 + 8 * i.val + 8 ≤ 736; have := i.isLt; omega))
  · intro i
    have saved : (frameMem s 96#64).read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
        s.readReg64 (savedRegister i.val) :=
      writeWords_word s.mem (s.sp - 96#64) (fun k => s.readReg64 (savedRegister k)) 12 i.val i.isLt (by decide)
    refine Eq.trans ?_ saved
    apply read64_eq_of_cells
    intro j
    let off := 8 * i.val + j.val
    let p := s.sp - 96#64 + BitVec.ofNat 64 off
    have address : s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val = p := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [address]
    have fits : off < 96 := by dsimp [off]; have := i.isLt; have := j.isLt; omega
    have inStack : (stackRegion s).Contains p := by
      have atSlot : p = (stackRegion s).base + BitVec.ofNat 64 (640 + off) := by
        rw [BitVec.ofNat_add, ← BitVec.add_assoc]
        change s.sp - 96#64 + _ = s.sp - 736#64 + 640#64 + _
        bv_omega
      rw [atSlot]
      exact caller_region_contains_offset _ entry.stackValid _
        (by change 640 + off < 736; omega)
    have offState : ¬(stateRegion s).Contains p := fun hit => entry.stateFullStack p ⟨hit, inStack⟩
    have hash : 64 ≤ (p - s.readReg64 .x0).toNat :=
      (by decide : 64 ≤ 200).trans (caller_outside_delta (stateRegion s) entry.stateValid p offState)
    let buffer := regionSlice (stateRegion s) 72 128
    have bufferValid := regionSlice_valid (stateRegion s) 72 128 entry.stateValid
      (by change 72 + 128 ≤ 200; decide)
    have bufferDisjoint : ¬buffer.Contains p := fun inside => offState
      (regionSlice_inside _ 72 128 entry.stateValid (by change 72 + 128 ≤ 200; decide) p inside)
    have pad : 128 ≤ (p - (s.readReg64 .x0 + 72#64)).toNat :=
      caller_outside_delta buffer bufferValid p bufferDisjoint
    have out : 64 ≤ (p - s.readReg64 .x1).toNat :=
      caller_outside_delta (digestRegion s) entry.digestValid p (fun hit => entry.digestStack p ⟨hit, inStack⟩)
    exact final_frame entry source p (stackDistance s off fits) hash pad out

set_option maxRecDepth 8192 in
theorem final_native {base s input} (entry : OutputEntry base s input) (source : TailLoaded s input) :
    LinkedPath s (finalDone s input.count) ∧
      SeedFrameRestored s (finalReturning (finalOutput s input.count)) (finalDone s input.count) := by
  have placement : FinalPlacement s input.count := ⟨preparation_grants entry.toBorrowEntry source,
    (last_block entry.toBorrowEntry source).2, (digest_site entry source).grant, final_return_grants entry source⟩
  exact final_replays s placement entry.pc entry.text entry.live

end Crypto.SHA512Final.ARM64
