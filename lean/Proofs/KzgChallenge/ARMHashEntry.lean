import Proofs.KzgChallenge.ARMTranscript
import Proofs.KzgChallenge.ARMFragments
import Proofs.KzgChallenge.ARMCallees

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Crypto.Kzg.Challenge.ARM64

open Arm64 (State Reg)
open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_inside regionSlice_valid disjoint_subsets stackRegion)
open Crypto.HMACSHA256.ARM64 (ShaResources writeWords_canRead writeWords_canWrite)

def argumentState (s : State) (first : Reg) : State :=
  let a := s.writeReg64 .x0 (s.readReg64 first)
  let b := a.writeReg64 .x1 (s.readReg64 .x22 + 131200#64)
  b.setPC (s.pc + 12#64)

set_option maxHeartbeats 2400000 in
theorem argument_effect (s : State) (first : Reg) (choice : first = .x22 ∨ first = .x19) :
    runDecoded (callArguments first) s = argumentState s first := by
  rcases choice with rfl | rfl
  all_goals
    simp (config := {decide := true}) [callArguments, argumentState, move, runDecoded,
      Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.execAddSubImm, Arm64.evalLogical,
      Arm64.shiftVal, Arm64.shift64, Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg,
      Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setPC, Arm64.State.advancePC,
      Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x19, Arm64.Reg.x22,
      addWithCarry64_add, BitVec.add_assoc]
  all_goals
    funext r
    by_cases h0 : r = 0#5 <;> by_cases h1 : r = 1#5 <;> simp_all (config := {decide := true})

def hashEntry (image : Image) (base : Word) (outBlob : State) : State :=
  called image base .hash (argumentState (committed outBlob) .x22)

theorem committed_preserves_read {image : Image} {base : Word} (c : Invocation image base) (outBlob : State)
    (copied : BlobCopyPrefix (blobStart c.cpu) outBlob 8192 8192)
    (p : Word) (n : Nat) (read : c.cpu.mem.canRead p n = true) :
    (committed outBlob).mem.canRead p n = true := by
  rw [(commitment_post c outBlob copied).2.1]
  apply writeWords_canRead
  rw [copied.memory]
  exact writeWords_canRead _ _ _ _ _ _ (metadata_canRead _ _ _ read)

theorem committed_preserves_write {image : Image} {base : Word} (c : Invocation image base) (outBlob : State)
    (copied : BlobCopyPrefix (blobStart c.cpu) outBlob 8192 8192)
    (p : Word) (n : Nat) : (committed outBlob).mem.canWrite p n = c.cpu.mem.canWrite p n := by
  rw [(commitment_post c outBlob copied).2.1, writeWords_canWrite, copied.memory,
    writeWords_canWrite, metadata_canWrite]

theorem hash_entry_regs {image : Image} {base : Word} (c : Invocation image base) (outBlob : State)
    (copied : BlobCopyPrefix (blobStart c.cpu) outBlob 8192 8192) :
    (hashEntry image base outBlob).readReg64 .x0 = c.cpu.readReg64 .x3 ∧
      (hashEntry image base outBlob).readReg64 .x1 = c.cpu.readReg64 .x3 + 131200#64 ∧
      (hashEntry image base outBlob).readReg64 .x19 = c.cpu.readReg64 .x0 ∧
      (hashEntry image base outBlob).readReg64 .x22 = c.cpu.readReg64 .x3 ∧
      (hashEntry image base outBlob).sp = c.cpu.sp - 96#64 ∧
      (hashEntry image base outBlob).readReg64 .lr = base + 160#64 ∧
      (hashEntry image base outBlob).status = .Running := by
  have commit := commitment_post c outBlob copied
  have regs := blob_end_regs c outBlob copied
  have x22 := (commit.2.2.2.2 .x22 (by decide) (by decide)).trans regs.2.2.2
  have x19 := (commit.2.2.2.2 .x19 (by decide) (by decide)).trans regs.2.1
  exact ⟨x22, congrArg (· + 131200#64) x22, x19, x22,
    commit.2.2.1.trans copied.stack,
    rfl, commit.2.2.2.1.trans (copied.live.trans c.running)⟩

private theorem child_input {image : Image} {base : Word} (c : Invocation image base) (outBlob : State)
    (copied : BlobCopyPrefix (blobStart c.cpu) outBlob 8192 8192) :
    callerInput (hashEntry image base outBlob) 131200 = hashInput (c.cpu.readReg64 .x3) := by
  unfold callerInput hashInput regionSlice workspace
  rw [(hash_entry_regs c outBlob copied).1]
  congr 1
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

theorem child_output {image : Image} {base : Word} (c : Invocation image base) (outBlob : State)
    (copied : BlobCopyPrefix (blobStart c.cpu) outBlob 8192 8192) :
    callerOutput (hashEntry image base outBlob) = hashOutput (c.cpu.readReg64 .x3) :=
  congrArg (fun p : Word => (⟨p, 32⟩ : Region)) (hash_entry_regs c outBlob copied).2.1

theorem child_stack {image : Image} {base : Word} (c : Invocation image base) (outBlob : State)
    (copied : BlobCopyPrefix (blobStart c.cpu) outBlob 8192 8192) :
    callerStack (hashEntry image base outBlob) = regionSlice (frame c.cpu) 0 416 := by
  unfold callerStack entryStack
  rw [(hash_entry_regs c outBlob copied).2.2.2.2.1, regionSlice, frame, stackRegion]
  congr 1
  bv_omega

theorem hash_entry_ready {image : Image} {base : Word} (c : Invocation image base) (outBlob : State)
    (copied : BlobCopyPrefix (blobStart c.cpu) outBlob 8192 8192)
    (code : (text image base .hash).CodeLoaded (committed outBlob).mem) :
    EncodedByteList (hashEntry image base outBlob).mem
      ((hashEntry image base outBlob).readReg64 .x0) (message c.blob c.commitment) ∧
      ShaResources (address image base .hash) (hashEntry image base outBlob) 131200 := by
  let s := hashEntry image base outBlob
  let m := callerInput s 131200
  let d := callerOutput s
  let st := callerStack s
  let sha := callerImage (address image base .hash)
  have h := hash_entry_regs c outBlob copied
  have w := c.exclusive_valid (r := workRegion c.cpu) (by simp [exclusiveRegions])
  have f := c.exclusive_valid (r := frame c.cpu) (by simp [exclusiveRegions])
  have shaIn : sha ∈ sharedRegions image base c.cpu := by simp [sha, sharedRegions]
  have fIn : frame c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
  have wIn : workRegion c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
  have readable (r : Region) (inside : ∀ p, r.Contains p → (scope image base c.cpu).protected p) :
      ∀ p, r.Contains p → s.mem.canRead p 1 = true :=
    fun p hit => committed_preserves_read c outBlob copied p 1 (c.readable p (inside p hit))
  have writable (r : Region) (inside : ∀ p, r.Contains p → (scope image base c.cpu).exclusive p) :
      ∀ p, r.Contains p → s.mem.canWrite p 1 = true := by
    intro p hit
    change (committed outBlob).mem.canWrite p 1 = true
    rw [committed_preserves_write c outBlob copied]
    exact c.write p (inside p hit)
  have mSub : ∀ p, m.Contains p → (workRegion c.cpu).Contains p := by
    intro p hit
    change (callerInput (hashEntry image base outBlob) 131200).Contains p at hit
    rw [child_input c outBlob copied] at hit
    exact regionSlice_inside _ _ _ w (by change _ ≤ 131232; decide) p hit
  have dSub : ∀ p, d.Contains p → (workRegion c.cpu).Contains p := by
    intro p hit
    change (callerOutput (hashEntry image base outBlob)).Contains p at hit
    rw [child_output c outBlob copied] at hit
    exact regionSlice_inside _ _ _ w (by change _ ≤ 131232; decide) p hit
  have stSub : ∀ p, st.Contains p → (frame c.cpu).Contains p := by
    intro p hit
    change (callerStack (hashEntry image base outBlob)).Contains p at hit
    rw [child_stack c outBlob copied] at hit
    exact regionSlice_inside _ _ _ f (by change _ ≤ 512; decide) p hit
  have digestSep : m.Disjoint d := by
    change (callerInput (hashEntry image base outBlob) 131200).Disjoint
      (callerOutput (hashEntry image base outBlob))
    rw [child_input c outBlob copied, child_output c outBlob copied]
    exact hash_regions_disjoint _ w
  have spAligned : s.sp.toNat % 16 = 0 := by
    change (hashEntry image base outBlob).sp.toNat % 16 = 0
    rw [h.2.2.2.2.1]
    exact Crypto.HMACSHA256.stackRegion_aligned c.cpu.sp 96 c.stackAligned (by decide)
      (by have := c.stackAvailable; omega)
  have spRoom : 416 ≤ s.sp.toNat := by
    change 416 ≤ (hashEntry image base outBlob).sp.toNat
    rw [h.2.2.2.2.1]
    have geometry := Crypto.HMACSHA256.frame_base_end c.cpu.sp 96 (by have := c.stackAvailable; omega)
    have size := c.stackAvailable
    omega
  have inputAlignment : (c.cpu.readReg64 .x3).toNat % 8 = 0 := c.aligned (workRegion c.cpu) (by simp)
  have outputAlignment : (c.cpu.readReg64 .x3 + 131200#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)]
    change ((c.cpu.readReg64 .x3).toNat + 131200) % 8 = 0
    omega
  refine ⟨?_, ⟨code, ?_, ?_, spAligned, spRoom, ?_, ?_, ?_, c.shared_valid shaIn, (fun p hit => digestSep p hit.symm),
    ?_, ?_, ?_, ?_, readable m (fun p hit => .inr ⟨_, wIn, mSub p hit⟩),
    readable st (fun p hit => .inr ⟨_, fIn, stSub p hit⟩),
    writable st (fun p hit => ⟨_, fIn, stSub p hit⟩),
    writable d (fun p hit => ⟨_, wIn, dSub p hit⟩)⟩⟩
  · rw [h.1]
    exact transcript_encoded c outBlob copied
  · simpa only [h.1] using inputAlignment
  · simpa only [h.2.1] using outputAlignment
  · rw [child_input c outBlob copied]
    exact regionSlice_valid _ _ _ w (by change _ ≤ 131232; decide)
  · rw [child_output c outBlob copied]
    exact regionSlice_valid _ _ _ w (by change _ ≤ 131232; decide)
  · rw [child_stack c outBlob copied]
    exact regionSlice_valid _ _ _ f (by change _ ≤ 512; decide)
  · intro p hit; exact c.frameWork p ⟨stSub p hit.2, dSub p hit.1⟩
  · exact disjoint_subsets (c.borrow _ wIn _ shaIn) dSub (fun _ hh => hh)
  · exact disjoint_subsets c.frameWork stSub mSub
  · exact disjoint_subsets (c.borrow _ fIn _ shaIn) stSub (fun _ hh => hh)

end Crypto.Kzg.Challenge.ARM64
