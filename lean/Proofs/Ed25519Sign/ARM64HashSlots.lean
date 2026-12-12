import Proofs.Ed25519Sign.ARM64Dispatch
import Proofs.Ed25519Hash.ARM64FinalAdmission
import Proofs.HMACSHA256.RegionSlice

namespace Crypto.Ed25519.Sign.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint stackRegion
  stackRegion_slice stackRegion_valid)

inductive HashSlot
  | nonce
  | challenge

def HashSlot.stage : HashSlot → Stage
  | .nonce => .nonceHash
  | .challenge => .challengeHash

def HashSlot.words : HashSlot → Nat
  | .nonce => 4
  | .challenge => 8

def HashSlot.prefixOffset : HashSlot → Nat
  | .nonce => 32
  | .challenge => 64

def HashSlot.digestOffset : HashSlot → Nat
  | .nonce => 128
  | .challenge => 192

def HashSlot.countOffset : HashSlot → Nat
  | .nonce => 1008
  | .challenge => 1016

def localFrame (root : BitVec 64) := stackRegion root 1792

set_option maxHeartbeats 2000000 in
theorem hash_setup (slot : HashSlot) (base : BitVec 64) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 (stageStart slot.stage)) :
    let entry := childEntry slot.stage s
    entry.pc = base + 880#64 ∧ entry.sp = s.sp ∧ entry.status = s.status ∧
    entry.readReg64 .x0 = s.sp + BitVec.ofNat 64 slot.prefixOffset ∧
    entry.readReg64 .x1 = base + BitVec.ofNat 64 slot.countOffset ∧
    entry.readReg64 .x2 = s.readReg64 .x19 ∧
    entry.readReg64 .x3 = s.sp + BitVec.ofNat 64 slot.digestOffset ∧ entry.mem = s.mem := by
  cases slot <;>
    simp only [HashSlot.stage, HashSlot.prefixOffset, HashSlot.countOffset,
      HashSlot.digestOffset, stageStart] at pc ⊢ <;>
    simp (config := {decide := true}) [childEntry, callDelta, stageSite, stageSetup, stageStart,
      stageTarget, Crypto.ARM64.Imported.runDecoded, Crypto.Ed25519.PublicKey.ARM64.linkedBranch,
      execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64, evalAddSub,
      State.readReg64, State.readReg, State.writeReg64, State.writeReg, State.advancePC, State.setPC,
      RegFile.read, RegFile.write, Crypto.ARM64.Imported.addWithCarry64_add, pc, BitVec.add_assoc,
      Crypto.Ed25519.Sign.ARM64.add, Crypto.Ed25519.Sign.ARM64.copy]

theorem hash_actual_setup (slot : HashSlot) (base : BitVec 64) (s entry : State)
    (pc : s.pc = base + BitVec.ofNat 64 (stageStart slot.stage))
    (projection : CPUProjection entry = CPUProjection (childEntry slot.stage s)) :
    entry.pc = base + 880#64 ∧ entry.sp = s.sp ∧ entry.status = s.status ∧
    entry.readReg64 .x0 = s.sp + BitVec.ofNat 64 slot.prefixOffset ∧
    entry.readReg64 .x1 = base + BitVec.ofNat 64 slot.countOffset ∧
    entry.readReg64 .x2 = s.readReg64 .x19 ∧
    entry.readReg64 .x3 = s.sp + BitVec.ofNat 64 slot.digestOffset := by
  obtain ⟨target, stack, status, arg0, arg1, arg2, arg3, _⟩ := hash_setup slot base s pc
  have reg (r : Reg) : entry.readReg64 r = (childEntry slot.stage s).readReg64 r := by
    simpa only [projection_read64] using congrArg (fun st : State => st.readReg64 r) projection
  exact ⟨(congrArg State.pc projection).trans target, (congrArg State.sp projection).trans stack,
    (congrArg State.status projection).trans status, (reg _).trans arg0, (reg _).trans arg1,
    (reg _).trans arg2, (reg _).trans arg3⟩

open Crypto.Ed25519.Hash.ARM64 (openingFrame prefixRegion countRegion OpeningMemory)

theorem hash_frame (slot : HashSlot) (base root : BitVec 64) (s entry : State)
    (pc : s.pc = base + BitVec.ofNat 64 (stageStart slot.stage))
    (sp : s.sp = root - 576#64)
    (projection : CPUProjection entry = CPUProjection (childEntry slot.stage s)) :
    openingFrame entry = regionSlice (localFrame root) 128 1088 ∧
    prefixRegion entry slot.words = regionSlice (localFrame root) (1216 + slot.prefixOffset) (8 * slot.words) ∧
    (⟨entry.readReg64 .x3, 64⟩ : Region) = regionSlice (localFrame root) (1216 + slot.digestOffset) 64 := by
  obtain ⟨_, stack, _, prefixArg, _, _, digestArg⟩ := hash_actual_setup slot base s entry pc projection
  have stackBase : (regionSlice (localFrame root) 1216 576).base = s.sp := by
    rw [localFrame, stackRegion_slice _ _ _ _ (by decide), sp]
  refine ⟨?_, ?_, ?_⟩
  · change stackRegion entry.sp 1088 = _
    rw [stack, sp, localFrame, stackRegion_slice _ _ _ _ (by decide)]
    unfold stackRegion
    rw [BitVec.sub_sub]
    rfl
  · change (⟨entry.readReg64 .x0, 8 * slot.words⟩ : Region) = _
    rw [prefixArg, ← stackBase]
    simp only [regionSlice, BitVec.ofNat_add, BitVec.add_assoc]
  · change (⟨entry.readReg64 .x3, 64⟩ : Region) = _
    rw [digestArg, ← stackBase]
    simp only [regionSlice, BitVec.ofNat_add, BitVec.add_assoc]

def hashCount (base : BitVec 64) (slot : HashSlot) : Region :=
  ⟨base + BitVec.ofNat 64 slot.countOffset, 8⟩

structure HashStack (root : BitVec 64) (m : Arm64.Memory) : Prop where
  space : 1792 ≤ root.toNat
  aligned : root &&& 15#64 = 0#64
  readable : ∀ p, (localFrame root).Contains p → m.canRead p 1 = true
  writable : ∀ p, (localFrame root).Contains p → m.canWrite p 1 = true

structure HashCounts (base root : BitVec 64) (m : Arm64.Memory) : Prop where
  valid : ∀ (slot : HashSlot), (hashCount base slot).Valid
  separate : ∀ (slot : HashSlot), (localFrame root).Disjoint (hashCount base slot)
  readable : ∀ (slot : HashSlot) p, (hashCount base slot).Contains p → m.canRead p 1 = true
  value : ∀ (slot : HashSlot), m.read64 (hashCount base slot).base = BitVec.ofNat 64 (8 * slot.words)

set_option maxHeartbeats 2000000 in
theorem admit_hash_opening (slot : HashSlot) (base root : BitVec 64) (s entry : State)
    (pc : s.pc = base + BitVec.ofNat 64 (stageStart slot.stage))
    (sp : s.sp = root - 576#64)
    (projection : CPUProjection entry = CPUProjection (childEntry slot.stage s))
    (stack : HashStack root entry.mem) (counts : HashCounts base root entry.mem) :
    OpeningMemory entry slot.words := by
  obtain ⟨_, childSP, _, _, countArg, _, _⟩ := hash_actual_setup slot base s entry pc projection
  obtain ⟨frame, prefixEq, _⟩ := hash_frame slot base root s entry pc sp projection
  have countRegionEq : countRegion entry = hashCount base slot := by
    change (⟨entry.readReg64 .x1, 8⟩ : Region) = _
    rw [countArg]
    rfl
  have valid := stackRegion_valid root 1792 stack.space
  have prefixFits : 1216 + slot.prefixOffset + 8 * slot.words ≤ 1792 := by
    cases slot <;> decide
  have prefixOrdered : 128 + 1088 ≤ 1216 + slot.prefixOffset := by omega
  have frameInside : ∀ p, (openingFrame entry).Contains p → (localFrame root).Contains p := by
    rw [frame]
    exact regionSlice_inside _ _ _ valid (by change 128 + 1088 ≤ 1792; decide)
  refine ⟨by cases slot <;> decide, ?_, ?_, ?_, ?_, countRegionEq.symm ▸ counts.valid slot,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [childSP, sp, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 576 ≤ root.toNat; have := stack.space; omega))]
    change 1088 ≤ root.toNat - 576
    have := stack.space
    omega
  · rw [childSP, sp]
    exact Crypto.Ed25519.PublicKey.ARM64.subAligned _ 576 (by have := stack.space; omega) (by decide)
      stack.aligned
  · rw [countArg]
    exact counts.value slot
  · rw [prefixEq]
    exact regionSlice_valid _ _ _ valid prefixFits
  · rw [frame, prefixEq]
    exact regionSlices_disjoint _ _ _ _ _ valid prefixOrdered prefixFits
  · rw [countRegionEq]
    exact Crypto.HMACSHA256.disjoint_subsets (counts.separate slot) frameInside (fun _ h => h)
  · rw [countRegionEq]
    exact counts.readable slot
  · rw [prefixEq]
    exact Crypto.HMACSHA256.readGrant_slice _ _ _ _ valid prefixFits stack.readable
  · exact fun p hit => stack.writable p (frameInside p hit)

open Crypto.Ed25519.Hash.ARM64 (LinkProfile linkedProgram shaRegion InitLinkMemory UpdateLinkMemory ClosingCall
  shaBase initBase updateBase)
open Crypto.SHA512.ARM64 (initImage)
open Crypto.HMACSHA256 (EncodedByteList disjoint_subsets)
open Crypto.Reference (ByteList)

structure HashMessage (m : Arm64.Memory) (base root : BitVec 64) (msg : ByteList) (extent : Nat) : Prop where
  valid : (⟨base, extent⟩ : Region).Valid
  extentFits : extent < 2 ^ 64
  aligned : base.toNat % 8 = 0
  layout : msg.WellFormed
  size : msg.size ≤ extent
  encoded : EncodedByteList m base msg
  readable : ∀ p, (⟨base, extent⟩ : Region).Contains p → m.canRead p 1 = true
  separate : (localFrame root).Disjoint ⟨base, extent⟩
  countFits : 64 + msg.bytes.size < 2 ^ 64

structure HashLink (profile : LinkProfile) (base root : BitVec 64) (m : Arm64.Memory) : Prop where
  text : (linkedProgram profile base).CodeLoaded m
  init : (initImage (initBase profile base)).CodeLoaded m
  final : (Crypto.SHA512Blocks.ARM64.Caller.final (shaBase profile base + 464#64)).CodeLoaded m
  shaValid : (shaRegion profile base).Valid
  shaSeparate : (localFrame root).Disjoint (shaRegion profile base)
  aligned : base.toNat % 4 = 0
  shaRead : ∀ p, (shaRegion profile base).Contains p → m.canRead p 1 = true
  iv : ∀ i : Fin 64, m.read8 ((shaRegion profile base).base + 2280#64 + BitVec.ofNat 64 i.val) =
    Crypto.SHA512.ARM64IV[i.val]!.toBitVec
  updateText : (Crypto.SHA512Update.ARM64.program (updateBase profile base)).CodeLoaded m
  blockText : (Crypto.SHA512Block.ARM64.blockProgram (updateBase profile base + 544#64)).CodeLoaded m
  single : m.read64 (updateBase profile base + 2184#64) = 1#64
  table : ∀ i : Fin 80, m.read64
    (updateBase profile base + 1480#64 + Crypto.SHA512Block.RISCV64.wordOffset i.val) =
      Crypto.Reference.SHA512Block.roundConstant i

set_option maxHeartbeats 2300000 in
def admit_hash (slot : HashSlot) (profile : LinkProfile) (base root : BitVec 64) (s entry : State)
    (pc : s.pc = base + BitVec.ofNat 64 (stageStart slot.stage))
    (live : s.status = .Running) (sp : s.sp = root - 576#64)
    (projection : CPUProjection entry = CPUProjection (childEntry slot.stage s))
    (stack : HashStack root entry.mem) (counts : HashCounts base root entry.mem)
    (link : HashLink profile (base + 880#64) root entry.mem)
    (message : ByteList) (extent : Nat)
    (input : HashMessage entry.mem (s.readReg64 .x19) root message extent)
    (prefixBytes : ByteArray) (prefixWidth : prefixBytes.size = 8 * slot.words)
    (prefixValue : ∀ i : Fin prefixBytes.size,
      entry.mem.read8 (s.sp + BitVec.ofNat 64 slot.prefixOffset + BitVec.ofNat 64 i.val) =
        prefixBytes[i.val]!.toBitVec) :
    ClosingCall profile (base + 880#64) := by
  have setup := hash_actual_setup slot base s entry pc projection
  have target := setup.1
  have status := setup.2.2.1
  have prefixArg := setup.2.2.2.1
  have messageArg := setup.2.2.2.2.2.1
  have geometry := hash_frame slot base root s entry pc sp projection
  have frame := geometry.1
  have digest := geometry.2.2
  have valid := stackRegion_valid root 1792 stack.space
  have frameFits : 128 + 1088 ≤ (localFrame root).bytes := by change 128 + 1088 ≤ 1792; decide
  have digestFits : 1216 + slot.digestOffset + 64 ≤ (localFrame root).bytes := by
    change 1216 + slot.digestOffset + 64 ≤ 1792
    cases slot <;> decide
  have frameInside : ∀ p, (openingFrame entry).Contains p → (localFrame root).Contains p := by
    rw [frame]
    exact regionSlice_inside _ _ _ valid frameFits
  have digestInside : ∀ p, (⟨entry.readReg64 .x3, 64⟩ : Region).Contains p → (localFrame root).Contains p := by
    rw [digest]
    exact regionSlice_inside _ _ _ valid digestFits
  have init : InitLinkMemory profile (base + 880#64) entry := by
    refine ⟨link.shaValid, disjoint_subsets link.shaSeparate frameInside (fun _ h => h),
      link.aligned, ?_, ?_, ?_⟩
    · exact Crypto.HMACSHA256.readGrant_slice _ _ _ _ link.shaValid (by change 2280 + 64 ≤ 2352; decide)
        link.shaRead
    · exact link.iv
    · exact link.init
  have update : UpdateLinkMemory profile (base + 880#64) entry := by
    refine ⟨link.shaValid, ?_, ?_, ?_, ?_, ?_⟩
    · exact link.shaRead
    · exact link.updateText
    · exact link.blockText
    · exact link.single
    · exact link.table
  refine { cpu := entry, words := slot.words, prefixBytes := prefixBytes, message := message, extent := extent
           pc := target, live := status.trans live, code := link.text
           opening := admit_hash_opening slot base root s entry pc sp projection stack counts
           initLink := init, update := update
           prefixWidth := prefixWidth, prefixValue := ?_, frameRead := ?_
           messageValid := ?_, extentFits := input.extentFits, messageAligned := ?_
           messageLayout := input.layout, messageSize := input.size, messageValue := ?_
           messageRead := ?_, messageFrame := ?_, fit := ?_
           finalCode := link.final, digestValid := ?_, digestFrame := ?_
           digestImage := disjoint_subsets link.shaSeparate digestInside (fun _ h => h)
           digestWrite := ?_ }
  · rw [prefixArg]; exact prefixValue
  · exact fun p hit => stack.readable p (frameInside p hit)
  · rw [messageArg]; exact input.valid
  · rw [messageArg]; exact input.aligned
  · rw [messageArg]; exact input.encoded
  · rw [messageArg]; exact input.readable
  · rw [messageArg]; exact disjoint_subsets input.separate frameInside (fun _ h => h)
  · rw [prefixWidth]
    have maximum : 8 * slot.words ≤ 64 := by cases slot <;> decide
    have := input.countFits
    omega
  · rw [digest]; exact regionSlice_valid _ _ _ valid digestFits
  · rw [digest, frame]
    exact fun p hit => regionSlices_disjoint _ _ _ _ _ valid (by omega) digestFits p ⟨hit.2, hit.1⟩
  · exact fun p hit => stack.writable p (digestInside p hit)

theorem hash_link_register (slot : HashSlot) (base : BitVec 64) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 (stageStart slot.stage)) :
    (childEntry slot.stage s).readReg64 .lr = base + BitVec.ofNat 64 (stageSite slot.stage + 4) := by
  let ready := Crypto.ARM64.Imported.runDecoded (stageSetup slot.stage) s
  have branch := Crypto.Ed25519.PublicKey.ARM64.linkedBranch_effect ready (callDelta slot.stage)
  change (Crypto.Ed25519.PublicKey.ARM64.linkedBranch ready (callDelta slot.stage)).readReg64 .lr = _
  have setupPC : ready.pc = s.pc + BitVec.ofNat 64 (4 * (stageSetup slot.stage).length) :=
    (stage_arguments slot.stage s).2.2.2
  rw [branch.link, setupPC, pc, stageSite]
  simp only [BitVec.ofNat_add, BitVec.add_assoc]

#print axioms hash_frame
#print axioms admit_hash_opening
#print axioms admit_hash

end Crypto.Ed25519.Sign.ARM64
