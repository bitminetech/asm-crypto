import Proofs.Ed25519PublicKey.ARM64ReboundExpandHash
import Proofs.Ed25519PublicKey.ARM64ExpandPrune

namespace Crypto.Ed25519.PublicKey.ARM64.Rebound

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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1100000 in
private theorem shaEntry_keepsSaved (windows : Bool) (s : Arm64.State)
    (aligned : s.spAligned = true) (slotAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (write : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (head : ExpandHeaderGrant (expandSaved s))
    (payload : CoordinateSnapshotGrant (expandPayloadEntry s) .x1 0 24)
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
  have actual := snapshotCoordinate_effect before .x1 0 24 (.inl rfl) payload
  have copied : (expandPayload s).mem =
      copiedCoordinate before (snapshotSrc before .x1 0) (snapshotDst before 24) :=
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
theorem shaEntry_savedWord (windows : Bool) (s : Arm64.State) (frame : SnapshotFrameGrant s)
    (header : ExpandHeaderGrant (expandSaved s)) (payload : CoordinateSnapshotGrant (expandPayloadEntry s) .x1 0 24)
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

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2900000 in
theorem restoreGrantFromDigest {windows base root s digest seed}
    (geometry : ExpandInvocationGeometry root s)
    (frame : SnapshotFrameGrant s) (header : ExpandHeaderGrant (expandSaved s))
    (payload : CoordinateSnapshotGrant (expandPayloadEntry s) .x1 0 24)
    (hash : ExpandHashResult windows s digest seed) (prune : ClampAccess digest)
    (layout : ExpandSeedLayout root (hashBase windows base) (expandSHAEntry windows s))
    (preserved : ∀ p, ¬(callMemory (hashBase windows base) (expandSHAEntry windows s) 56).scope.exclusive p →
      digest.mem.cells p = (expandSHAEntry windows s).mem.cells p)
    (read : ∀ i : Fin 12, s.mem.canRead (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    ExpandRestoreGrant s (runDecoded expandClamp digest) := by
  let done := runDecoded expandClamp digest
  let stack := stackRegion root 1504
  let save := regionSlice stack 1120 96
  let memory := callMemory (hashBase windows base) (expandSHAEntry windows s) 56
  have stackValid := stackRegion_valid root 1504 geometry.stackSpace
  have saveFits : 1120 + 96 ≤ stack.bytes := by change 1120 + 96 ≤ 1504; decide
  have targetFits : 1216 + 64 ≤ stack.bytes := by change 1216 + 64 ≤ 1504; decide
  have saveValid := regionSlice_valid stack 1120 96 stackValid saveFits
  have saveAddr : s.sp - 96#64 = save.base := by
    change s.sp - 96#64 = (regionSlice (stackRegion root 1504) 1120 96).base
    rw [stackRegion_slice _ _ _ _ (by decide), geometry.stack, BitVec.sub_sub]
    rfl
  have savedAligned : (s.sp - 96#64) &&& 15#64 = 0#64 := frame.frameAligned
  have dst : clampOutput digest = s.readReg64 .x0 :=
    (hash.abi.saved ⟨2, by decide⟩).trans (expandSHAEntry_destination windows s).2
  have output : memory.digest.base = clampOutput digest := by
    change (expandSHAEntry windows s).readReg64 .x1 = clampOutput digest
    exact (expandSHAEntry_destination windows s).1.trans dst.symm
  have validOutput : memory.digest.Valid :=
    layout.outputRegion.symm ▸ regionSlice_valid stack 1216 64 stackValid targetFits
  have saveAway (p : Word) (inside : save.Contains p) : ¬ memory.digest.Contains p := fun touched =>
    regionSlices_disjoint stack 1120 96 1216 64 stackValid (by decide) targetFits p
      ⟨inside, layout.outputRegion ▸ touched⟩
  have frameAway (p : Word) (inside : save.Contains p) : ¬ memory.frame.Contains p := fun touched =>
    regionSlices_disjoint stack 0 1056 1120 96 stackValid (by decide) saveFits p
      ⟨layout.frameRegion ▸ touched, inside⟩
  have clampMem : done.mem = clampedMemory digest := clamp_memory digest prune
  obtain ⟨events, native⟩ := hash.path
  refine ⟨savedAligned, ?_, ?_⟩
  · intro i
    have before := native.keepsReadable _ 8 (read i)
    rw [clampMem]
    unfold clampedMemory
    exact canRead_write8 _ _ _ _ _ (canRead_write8 _ _ _ _ _ before)
  · intro i
    let w := s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)
    have unchanged : done.mem.read64 w = (expandSHAEntry windows s).mem.read64 w := by
      apply read64_eq_of_cells
      intro j
      let p := w + BitVec.ofNat 64 j.val
      have addr : p = save.base + BitVec.ofNat 64 (8 * i.val + j.val) := by
        dsimp only [p, w]
        rw [saveAddr, BitVec.ofNat_add, BitVec.add_assoc]
      have inSave : save.Contains p := by
        rw [addr]
        exact caller_region_contains_offset _ saveValid _ (by change 8 * i.val + j.val < 96; have := i.isLt; have := j.isLt; omega)
      have apart : ¬ memory.digest.Contains p := saveAway p inSave
      have other : ¬ memory.frame.Contains p := frameAway p inSave
      have dst0 : p ≠ clampOutput digest := by
        intro eq
        apply apart
        rw [eq, ← output]
        simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
          caller_region_contains_offset memory.digest validOutput 0 (by change 0 < 64; decide)
      have dst31 : p ≠ clampOutput digest + 31#64 := by
        intro eq
        apply apart
        rw [eq, ← output]
        exact caller_region_contains_offset memory.digest validOutput 31 (by change 31 < 64; decide)
      have keep : done.mem.cells p = digest.mem.cells p := by
        rw [clampMem]
        exact (cells_write8_outside _ _ _ _ dst31).trans (cells_write8_outside _ _ _ _ dst0)
      exact keep.trans (preserved p (fun h => h.elim apart other))
    exact unchanged.trans (shaEntry_savedWord windows s frame header payload i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2800000 in
theorem expandHash_keepsRootSave {windows base root s digest seed}
    (geometry : ExpandInvocationGeometry root s)
    (frame : SnapshotFrameGrant s) (header : ExpandHeaderGrant (expandSaved s))
    (payload : CoordinateSnapshotGrant (expandPayloadEntry s) .x1 0 24)
    (hash : ExpandHashResult windows s digest seed)
    (layout : ExpandSeedLayout root (hashBase windows base) (expandSHAEntry windows s))
    (preserved : ∀ p, ¬(callMemory (hashBase windows base) (expandSHAEntry windows s) 56).scope.exclusive p →
      digest.mem.cells p = (expandSHAEntry windows s).mem.cells p)
    (prune : ClampAccess digest) (i : Fin 96) :
    let p := root - 96#64 + BitVec.ofNat 64 i.val
    (runDecoded expandClamp digest).mem.cells p = s.mem.cells p := by
  let p := root - 96#64 + BitVec.ofNat 64 i.val
  let stack := stackRegion root 1504
  let save := regionSlice stack 1408 96
  let mem := callMemory (hashBase windows base) (expandSHAEntry windows s) 56
  have stackValid := stackRegion_valid root 1504 geometry.stackSpace
  have saveFits : 1408 + 96 ≤ stack.bytes := by change 1408 + 96 ≤ 1504; decide
  have targetFits : 1216 + 64 ≤ stack.bytes := by change 1216 + 64 ≤ 1504; decide
  have saveValid := regionSlice_valid stack 1408 96 stackValid saveFits
  have locate : save.base = root - 96#64 := by
    change (regionSlice (stackRegion root 1504) 1408 96).base = _
    rw [stackRegion_slice _ _ _ _ (by decide)]
  have held : save.Contains p := by
    change save.Contains (root - 96#64 + BitVec.ofNat 64 i.val)
    rw [← locate]
    exact caller_region_contains_offset _ saveValid _ i.isLt
  have away : ¬ mem.digest.Contains p := fun hits =>
    regionSlices_disjoint stack 1216 64 1408 96 stackValid (by decide) saveFits p
      ⟨layout.outputRegion ▸ hits, held⟩
  have safe : ¬ mem.frame.Contains p := fun hits =>
    regionSlices_disjoint stack 0 1056 1408 96 stackValid (by decide) saveFits p
      ⟨layout.frameRegion ▸ hits, held⟩
  have saved : (expandSaved s).mem = frameMem s 96#64 := by
    unfold expandSaved expandSave
    rw [enter_caller s _ frame.aligned frame.frameAligned frame.write]
    rfl
  have g (n : Nat) (fits : n < 96) :
      24 ≤ ((-96#64 + BitVec.ofNat 64 n) - (-448#64)).toNat ∧
      32 ≤ ((-96#64 + BitVec.ofNat 64 n) - (-424#64)).toNat ∧
      96 ≤ ((-96#64 + BitVec.ofNat 64 n) - (-384#64)).toNat := by
    have additive (x : Word) : (-96#64 + BitVec.ofNat 64 n) - x = (-96#64 - x) + BitVec.ofNat 64 n := by
      simp only [BitVec.sub_eq_add_neg]
      ac_rfl
    rw [additive, additive, additive]
    change 24 ≤ (352#64 + BitVec.ofNat 64 n).toNat ∧
      32 ≤ (328#64 + BitVec.ofNat 64 n).toNat ∧ 96 ≤ (288#64 + BitVec.ofNat 64 n).toNat
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    have small : n % 18446744073709551616 = n := Nat.mod_eq_of_lt (by omega)
    rw [small, Nat.mod_eq_of_lt (by omega : 352 + n < 18446744073709551616),
      Nat.mod_eq_of_lt (by omega : 328 + n < 18446744073709551616),
      Nat.mod_eq_of_lt (by omega : 288 + n < 18446744073709551616)]
    omega
  have gap n a (eq : a = root + n) : p - a = (-96#64 + BitVec.ofNat 64 i.val) - n := by
    have coord : p = root + (-96#64 + BitVec.ofNat 64 i.val) := by
      simp only [p, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [eq, coord]
    apply BitVec.sub_eq_iff_eq_add.mpr
    simp only [BitVec.sub_eq_add_neg]
    calc
      root + (-96#64 + BitVec.ofNat 64 i.val) =
        ((-96#64 + BitVec.ofNat 64 i.val) + (-n + n)) + root := by rw [BitVec.add_comm (-n) n, ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.add_zero, BitVec.add_comm]
      _ = (-96#64 + BitVec.ofNat 64 i.val + -n) + (root + n) := by ac_rfl
  have a := gap (-448#64) (s.sp - 160#64) (by rw [geometry.stack, BitVec.sub_sub, BitVec.sub_eq_add_neg]; rfl)
  have b := gap (-424#64) (s.sp - 160#64 + 24#64) (by
    rw [geometry.stack, BitVec.sub_sub, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl)
  have c := gap (-384#64) (s.sp - 96#64) (by rw [geometry.stack, BitVec.sub_sub, BitVec.sub_eq_add_neg]; rfl)
  have dst : mem.digest.base = clampOutput digest :=
    (expandSHAEntry_destination windows s).1.trans
      ((hash.abi.saved ⟨2, by decide⟩).trans (expandSHAEntry_destination windows s).2).symm
  have outValid := layout.outputRegion.symm ▸ (regionSlice_valid stack 1216 64 stackValid targetFits)
  have low : p ≠ clampOutput digest := by
    intro eq
    apply away
    rw [eq, ← dst]
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      caller_region_contains_offset mem.digest outValid 0 (by change 0 < 64; decide)
  have high : p ≠ clampOutput digest + 31#64 := by
    intro eq
    apply away
    rw [eq, ← dst]
    exact caller_region_contains_offset mem.digest outValid 31 (by change 31 < 64; decide)
  have tail : (runDecoded expandClamp digest).mem.cells p = digest.mem.cells p := by
    rw [clamp_memory digest prune]
    exact (cells_write8_outside _ _ _ _ high).trans (cells_write8_outside _ _ _ _ low)
  have initial : (expandSaved s).mem.cells p = s.mem.cells p := by
    rw [saved]
    exact writeWords_outside _ _ _ 12 _ (c.symm ▸ (g _ i.isLt).2.2)
  exact tail.trans ((preserved _ (fun hits => hits.elim away safe)).trans
    ((shaEntry_keepsSaved windows s frame.aligned frame.frameAligned frame.write header payload p
      (a.symm ▸ (g _ i.isLt).1) (b.symm ▸ (g _ i.isLt).2.1)).trans initial))

def KeepsRootSave (root : Word) (before after : Arm64.State) : Prop :=
  ∀ i : Fin 96, after.mem.cells (root - 96#64 + BitVec.ofNat 64 i.val) =
    before.mem.cells (root - 96#64 + BitVec.ofNat 64 i.val)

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
  scalar : ∀ j : Fin 32, out.mem.read8 (s.readReg64 .x0 + BitVec.ofNat 64 j.val) =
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
  have outPtr : clampOutput digest = s.readReg64 .x0 :=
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
  change done.mem.read8 (s.readReg64 .x0 + BitVec.ofNat 64 j.val) = _
  rw [show done.mem = ready.mem from memory, ← outPtr]
  exact clamp_reference digest prune (hashSeed seed) digestBytes j

theorem clampGrants {windows s out seed}
    (hash : ExpandHashResult windows s out seed)
    (input : ∀ offset ∈ ([0#64, 31#64] : List Word),
      s.mem.canRead (s.readReg64 .x0 + offset) 1 = true ∧ s.mem.canWrite (s.readReg64 .x0 + offset) 1 = true) :
    ClampAccess out := by
  have dest : clampOutput out = s.readReg64 .x0 :=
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

set_option maxRecDepth 8192 in
theorem expand_reboundResult {windows expandBase root s seed authority}
    (entry : ExpandInvocationGeometry root s)
    (frame : SnapshotFrameGrant s) (header : ExpandHeaderGrant (expandSaved s))
    (payload : CoordinateSnapshotGrant (expandPayloadEntry s) .x1 0 24)
    (seedBytes : ∀ i : Fin 32, (expandPayloadEntry s).mem.read8
      ((expandPayloadEntry s).readReg64 .x1 + BitVec.ofNat 64 i.val) = seed[i.val].toBitVec)
    (pc : s.pc = expandBase) (live : s.status = .Running) (image : (expandProgram windows expandBase).CodeLoaded s.mem)
    (shaValid : (callMemory (hashBase windows expandBase) (expandSHAEntry windows s) 56).image.Valid)
    (apart : (stackRegion root 1504).Disjoint
      (callMemory (hashBase windows expandBase) (expandSHAEntry windows s) 56).image)
    (grants : ExpandSeedAuthority root (hashBase windows expandBase) (expandSHAEntry windows s) authority)
    (shaImage : LinkedImage (hashBase windows expandBase) (expandSHAEntry windows s).mem)
    (fetch : ∀ admitted : CallerEntry (hashBase windows expandBase) (expandSHAEntry windows s) (seedDescriptor seed) 56 authority,
      let call := reboundSeedCall (hashBase windows expandBase) (expandSHAEntry windows s) seed authority admitted
      ∀ events, LinkedReplay call.view events call.out →
        ∀ e ∈ events, ∀ j < 4, ((expandSHAEntry windows s).mem.perm (e.pc + BitVec.ofNat 64 j)).x = true)
    (data : ∀ admitted : CallerEntry (hashBase windows expandBase) (expandSHAEntry windows s) (seedDescriptor seed) 56 authority,
      let call := reboundSeedCall (hashBase windows expandBase) (expandSHAEntry windows s) seed authority admitted
      ∀ events, LinkedReplay call.view events call.out →
        ∀ e ∈ events, ∀ a ∈ e.accesses, a.Allowed (expandSHAEntry windows s).mem)
    (prune : ∀ offset ∈ ([0#64, 31#64] : List Word),
      s.mem.canRead (s.readReg64 .x0 + offset) 1 = true ∧ s.mem.canWrite (s.readReg64 .x0 + offset) 1 = true)
    (savedReads : ∀ i : Fin 12, s.mem.canRead (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    ∃ out, ExpandResult s out seed := by
  have replayed := expand_prefixFromEntry frame header payload pc live image
  have layout := shaLayout replayed entry shaValid apart
  obtain ⟨digest, completed, keep⟩ := expand_hashFramed entry frame header payload seedBytes pc live image
    shaValid apart grants shaImage fetch data
  have clamp := clampGrants completed prune
  have restore := restoreGrantFromDigest entry frame header payload completed clamp layout keep savedReads
  obtain ⟨_, native⟩ := completed.path
  exact ⟨_, expand_finishRebound replayed completed live (native.keepsCode image) clamp restore⟩

set_option maxRecDepth 8192 in
theorem expand_physicalResult {windows expandBase root s seed authority}
    (entry : ExpandInvocationGeometry root s)
    (frame : SnapshotFrameGrant s) (header : ExpandHeaderGrant (expandSaved s))
    (payload : CoordinateSnapshotGrant (expandPayloadEntry s) .x1 0 24)
    (seedBytes : ∀ i : Fin 32, (expandPayloadEntry s).mem.read8
      ((expandPayloadEntry s).readReg64 .x1 + BitVec.ofNat 64 i.val) = seed[i.val].toBitVec)
    (pc : s.pc = expandBase) (live : s.status = .Running) (image : (expandProgram windows expandBase).CodeLoaded s.mem)
    (shaValid : (callMemory (hashBase windows expandBase) (expandSHAEntry windows s) 56).image.Valid)
    (apart : (stackRegion root 1504).Disjoint
      (callMemory (hashBase windows expandBase) (expandSHAEntry windows s) 56).image)
    (grants : ExpandSeedAuthority root (hashBase windows expandBase) (expandSHAEntry windows s) authority)
    (shaImage : LinkedImage (hashBase windows expandBase) (expandSHAEntry windows s).mem)
    (physical : PhysicalSeedGrants (hashBase windows expandBase) (expandSHAEntry windows s) seed)
    (prune : ∀ offset ∈ ([0#64, 31#64] : List Word),
      s.mem.canRead (s.readReg64 .x0 + offset) 1 = true ∧ s.mem.canWrite (s.readReg64 .x0 + offset) 1 = true)
    (savedReads : ∀ i : Fin 12, s.mem.canRead (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    ∃ out, ExpandResult s out seed := by
  have replayed := expand_prefixFromEntry frame header payload pc live image
  have layout := shaLayout replayed entry shaValid apart
  obtain ⟨digest, completed, keep⟩ := expand_hashPhysical entry frame header payload seedBytes pc live image
    shaValid apart grants shaImage physical
  have clamp := clampGrants completed prune
  have restore := restoreGrantFromDigest entry frame header payload completed clamp layout keep savedReads
  obtain ⟨_, native⟩ := completed.path
  exact ⟨_, expand_finishRebound replayed completed live (native.keepsCode image) clamp restore⟩

end Crypto.Ed25519.PublicKey.ARM64.Rebound
