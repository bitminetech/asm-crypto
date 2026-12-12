import Proofs.Ed25519Expand.ARM64PrefixTrace
import Proofs.Ed25519PublicKey.ARM64ReboundSeedUniform
import Proofs.Ed25519PublicKey.ARM64ExpandPrune

namespace Crypto.Ed25519.Expand.ARM64

open Crypto.Reference.SHA512Block (Word hashSeed)
open Crypto.ARM64.Imported (runDecoded caller_region_contains_offset cells_write8_outside canRead_write8 canWrite_write8)
open Crypto.Poly1305.ARM64 (enter_caller)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords writeWords_word writeWords_outside read64_eq_of_cells)
open Crypto.HMACSHA256.ARM64 (savedRegister stack_mask)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice stackRegion_aligned regionSlice
  regionSlices_disjoint regionSlice_valid)
open Crypto.Baseline (Authority Region)
open Crypto.SHA512Blocks.ARM64.Caller (callMemory CallerEntry LinkedImage)
open Crypto.SHA512Block.ARM64 (SeedFrameRestored)
open Crypto.Ed25519.PublicKey (prunedBytes)
open Crypto.Ed25519.PublicKey.ARM64 (CoordinateSnapshotGrant snapshotDst snapshotSrc copiedCoordinate)
open Crypto.Ed25519.PublicKey.ARM64 (ClampAccess ClampGrant clampOutput clampLow_effect clampHigh_effect clampLowered clampHighCode clamp_reference LinkedPath LinkedReplay)
open Crypto.SHA512Blocks.ARM64.Caller (OrdinaryABI)

structure ExpandHashResult (windows : LinkProfile) (s out : Arm64.State) (seed : Vector UInt8 32) : Prop where
  path : LinkedPath s out
  abi : OrdinaryABI (expandSHAEntry windows s) out
  digest : ∀ i : Fin 64, out.mem.read8 (s.readReg64 .x1 + BitVec.ofNat 64 i.val) = (hashSeed seed)[i.val].toBitVec

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1100000 in
private theorem shaEntry_keepsSaved (windows : LinkProfile) (s : Arm64.State)
    (aligned : s.spAligned = true) (slotAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (write : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (head : ExpandHeaderGrant (expandSaved s))
    (payload : CoordinateSnapshotGrant (expandPayloadEntry s) .x0 0 24)
    (p : Word)
    (beforeHeader : 24 ≤ (p - (s.sp - 160#64)).toNat)
    (beforeCopy : 32 ≤ (p - (s.sp - 160#64 + 24#64)).toNat) :
    (expandSHAEntry windows s).mem.cells p = (expandSaved s).mem.cells p := by
  let saved := expandSaved s
  let before := expandPayloadEntry s
  have savedSP : saved.sp = s.sp - 160#64 := by
    unfold saved expandSaved expandSave
    rw [enter_caller s _ aligned slotAligned write]
    change s.sp - 96#64 - 64#64 = s.sp - 160#64
    rw [BitVec.sub_sub]
    rfl
  have formed := expandHeader_effect saved head
  have beforeArgs := expandPayloadEntry_effect s
  have headMem : before.mem = writeWords saved.mem saved.sp headerWord 3 :=
    beforeArgs.2.2.2.trans formed.2.2
  have headKept : before.mem.cells p = saved.mem.cells p := by
    rw [headMem, savedSP]
    exact writeWords_outside _ _ _ 3 _ beforeHeader
  have dst : snapshotDst before 24 = s.sp - 160#64 + 24#64 := by
    rw [snapshotDst, show before.readReg64 .x15 = (expandHeader s).sp from beforeArgs.2.1,
      show (expandHeader s).sp = saved.sp from formed.1, savedSP]
    rfl
  have actual := snapshotCoordinate_effect before 0 24 payload
  have copied : (expandPayload s).mem =
      copiedCoordinate before (snapshotSrc before .x0 0) (snapshotDst before 24) :=
    (congrArg Arm64.State.mem (expandPayload_shape s)).trans actual.memory
  have copyKept : (expandPayload s).mem.cells p = before.mem.cells p := by
    rw [copied, copyAsWords, dst]
    exact writeWords_outside _ _ _ 4 _ beforeCopy
  exact (congrArg (fun m : Arm64.Memory => m.cells p) (expandArgumentMemory windows s)).trans
    (copyKept.trans headKept)

private theorem savedSlotGap (sp : Word) (i : Fin 12) (j : Fin 8) :
    let p := sp - 96#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
    24 ≤ (p - (sp - 160#64)).toNat ∧ 32 ≤ (p - (sp - 160#64 + 24#64)).toNat := by
  have cancel (p a b : Word) : p + a - (p + b) = a - b := by
    apply BitVec.sub_eq_iff_eq_add.mpr
    calc
      p + a = a + p := by ac_rfl
      _ = (a - b + b) + p := by rw [BitVec.sub_add_cancel]
      _ = (a - b) + (p + b) := by ac_rfl
  simp only [BitVec.sub_eq_add_neg sp, BitVec.add_assoc, cancel]
  revert i j
  decide +kernel

set_option maxRecDepth 8192 in
theorem shaEntry_savedWord (windows : LinkProfile) (s : Arm64.State) (frame : SnapshotFrameGrant s)
    (header : ExpandHeaderGrant (expandSaved s)) (payload : CoordinateSnapshotGrant (expandPayloadEntry s) .x0 0 24)
    (i : Fin 12) :
    (expandSHAEntry windows s).mem.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
      s.readReg64 (savedRegister i.val) := by
  let p := s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)
  have same : (expandSHAEntry windows s).mem.read64 p = (expandSaved s).mem.read64 p := by
    apply read64_eq_of_cells
    intro j
    have gaps := savedSlotGap s.sp i j
    exact shaEntry_keepsSaved windows s frame.aligned frame.frameAligned frame.write header payload
      (p + BitVec.ofNat 64 j.val) gaps.1 gaps.2
  have savedMem : (expandSaved s).mem = frameMem s 96#64 := by
    unfold expandSaved expandSave
    rw [enter_caller s _ frame.aligned frame.frameAligned frame.write]
    rfl
  exact same.trans ((congrArg (fun m : Arm64.Memory => m.read64 p) savedMem).trans
    (writeWords_word s.mem (s.sp - 96#64) (fun k => s.readReg64 (savedRegister k)) 12 i.val i.isLt (by decide)))

structure ExpandRestoreGrant (s ready : Arm64.State) : Prop where
  aligned : (s.sp - 96#64) &&& 15#64 = 0#64
  read : ∀ i : Fin 12, ready.mem.canRead (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  words : ∀ i : Fin 12, ready.mem.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
    s.readReg64 (savedRegister i.val)

theorem expandRestore_memory (s ready : Arm64.State) (restore : ExpandRestoreGrant s ready)
    (sp : ready.sp = s.sp - 96#64 - 64#64) (live : ready.status = s.status) :
    (runDecoded expandRestore ready).mem = ready.mem :=
  (Crypto.AES128CTR.ARM64.caller_restores s ready 64#12 restore.aligned restore.read restore.words sp live).2.2.2.1

theorem expandClamp_stack {windows base s digest seed} (entered : ExpandPrefixResult windows base s)
    (hash : ExpandHashResult windows s digest seed) (prune : ClampAccess digest) :
    (runDecoded expandClamp digest).sp = s.sp - 96#64 - 64#64 := by
  have lo := clampLow_effect digest prune.low
  have hi := clampHigh_effect (clampLowered digest) prune.high
  exact hi.stack.trans (lo.stack.trans (hash.abi.stack.trans
    (entered.stack.trans (by rw [BitVec.sub_sub]; rfl))))

theorem expandClamp_live {windows s digest seed} (hash : ExpandHashResult windows s digest seed)
    (prune : ClampAccess digest) : (runDecoded expandClamp digest).status = .Running :=
  (clampHigh_effect (clampLowered digest) prune.high).status.trans
    ((clampLow_effect digest prune.low).status.trans hash.abi.live)

structure ExpandResult (s out : Arm64.State) (seed : Vector UInt8 32) : Prop where
  native : LinkedPath s out
  stack : out.sp = s.sp
  returns : out.pc = s.readReg64 .lr
  live : out.status = .Running
  registers : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  scalar : ∀ j : Fin 32, out.mem.read8 (s.readReg64 .x1 + BitVec.ofNat 64 j.val) =
    (prunedBytes (hashSeed seed))[j.val].toBitVec

set_option maxRecDepth 16384 in
theorem expand_finishRebound {windows base s digest seed}
    (replayed : ExpandPrefixResult windows base s)
    (hash : ExpandHashResult windows s digest seed)
    (live : s.status = .Running)
    (text : (expandProgram windows base).CodeLoaded digest.mem)
    (prune : ClampAccess digest)
    (restore : ExpandRestoreGrant s (runDecoded expandClamp digest)) :
    ExpandResult s (runDecoded expandRestore (runDecoded expandClamp digest)) seed := by
  let ready := runDecoded expandClamp digest
  let done := runDecoded expandRestore ready
  have outPtr : clampOutput digest = s.readReg64 .x1 :=
    (hash.abi.saved ⟨2, by decide⟩).trans (expandSHAEntry_destination windows s).2
  have result := expandCall_effect windows base (expandCallSite s) replayed.sitePC
  have pc : digest.pc = base + 96#64 := hash.abi.returnPC.trans result.link
  have lo := clampLow_effect digest prune.low
  have hi := clampHigh_effect (clampLowered digest) prune.high
  have back : ready.pc = base + 124#64 := by
    change (runDecoded clampHighCode (clampLowered digest)).pc = _
    rw [hi.pc, lo.pc, pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have alive : ready.status = .Running := hi.status.trans (lo.status.trans hash.abi.live)
  have readySP : ready.sp = s.sp - 96#64 - 64#64 := by
    exact hi.stack.trans (lo.stack.trans (hash.abi.stack.trans
      (replayed.stack.trans (by rw [BitVec.sub_sub]; rfl))))
  obtain ⟨returnPC, stack, status, memory, regs⟩ :=
    Crypto.AES128CTR.ARM64.caller_restores s ready 64#12 restore.aligned restore.read restore.words readySP
      (alive.trans live.symm)
  have clamp := ExpandPath.fragment (expand_decodes windows).2.2.2.2.2.1 pc text alive
  have ret := ExpandPath.fragment (expand_decodes windows).2.2.2.2.2.2 back (clamp.keepCode text) (status.trans live)
  refine ⟨hash.path.trans (clamp.trans ret).linked, stack, returnPC, status.trans live, regs, fun j => ?_⟩
  have digestBytes (i : Fin 64) : digest.mem.read8 (clampOutput digest + BitVec.ofNat 64 i.val) =
      (hashSeed seed)[i.val].toBitVec := by rw [outPtr]; exact hash.digest i
  change done.mem.read8 (s.readReg64 .x1 + BitVec.ofNat 64 j.val) = _
  rw [show done.mem = ready.mem from memory, ← outPtr]
  exact clamp_reference digest prune (hashSeed seed) digestBytes j

theorem clampGrants {windows s out seed}
    (hash : ExpandHashResult windows s out seed)
    (input : ∀ offset ∈ ([0#64, 31#64] : List Word),
      s.mem.canRead (s.readReg64 .x1 + offset) 1 = true ∧ s.mem.canWrite (s.readReg64 .x1 + offset) 1 = true) :
    ClampAccess out := by
  have dest : clampOutput out = s.readReg64 .x1 :=
    (hash.abi.saved ⟨2, by decide⟩).trans (expandSHAEntry_destination windows s).2
  obtain ⟨_, path⟩ := hash.path
  have low : ClampGrant out 0#64 := by
    constructor <;> rw [dest]
    · exact path.keepsReadable _ _ (input 0 (by simp)).1
    · exact path.keepsWritable _ _ (input 0 (by simp)).2
  have effect := clampLow_effect out low
  constructor
  · exact low
  · constructor <;> rw [effect.target, dest, effect.memory]
    · exact canRead_write8 _ _ _ _ _ (path.keepsReadable _ _ (input 31 (by simp)).1)
    · exact (canWrite_write8 _ _ _ _ _).trans (path.keepsWritable _ _ (input 31 (by simp)).2)

end Crypto.Ed25519.Expand.ARM64
