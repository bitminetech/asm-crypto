import Proofs.Ed25519PublicKey.ARM64CallerExpandFrame
import Proofs.Ed25519PublicKey.ARM64CallerSHAWrapper
import Proofs.Ed25519PublicKey.ARM64ExpandPublicTrace
import Proofs.SHA512Block.ARM64SeedWrapperOutside

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions frameMem savedRegister writeWords_word read64_eq_of_cells)
open Crypto.Poly1305.ARM64 (enter_caller fragment_replay checkStraightLine_permitted)
open Crypto.Reference.SHA512Block (Word)
open Crypto.Ed25519.PublicKey (CallerGeometry)
open Crypto.SHA512Block.ARM64

private theorem depthDistance (root : Word) (a b : Nat) (smallA : a ≤ 1504) (smallB : b ≤ 1504)
    (i : Fin 96) :
    (root - BitVec.ofNat 64 a + BitVec.ofNat 64 i.val - (root - BitVec.ofNat 64 b)).toNat =
      (2^64 - (1504 - b) + (1504 - a + i.val)) % 2^64 := by
  rw [inStack root a (1504 - a) (by omega), inStack root b (1504 - b) (by omega),
    BitVec.add_assoc, ← BitVec.ofNat_add, shifted_delta, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by have := i.isLt; omega : 1504 - a + i.val < 2^64),
    Nat.mod_eq_of_lt (by omega : 1504 - b < 2^64)]

set_option maxRecDepth 8192 in
private theorem expandDistances (root : Word) (i : Fin 96) :
    let p := root - 384#64 + BitVec.ofNat 64 i.val
    24 ≤ (p - (root - 448#64)).toNat ∧ 32 ≤ (p - (root - 424#64)).toNat ∧
    96 ≤ (p - (root - 544#64)).toNat ∧ 72 ≤ (p - (root - 752#64)).toNat ∧
    96 ≤ (p - (root - 848#64)).toNat ∧ 640 ≤ (p - (root - 1488#64)).toNat ∧
    8 ≤ (p - (root - 688#64)).toNat ∧ 128 ≤ (p - (root - 680#64)).toNat ∧
    64 ≤ (p - (root - 288#64)).toNat ∧ 1 ≤ (p - (root - 257#64)).toNat := by
  have table : ∀ j : Fin 96,
      24 ≤ (2^64 - (1504 - 448) + (1504 - 384 + j.val)) % 2^64 ∧
      32 ≤ (2^64 - (1504 - 424) + (1504 - 384 + j.val)) % 2^64 ∧
      96 ≤ (2^64 - (1504 - 544) + (1504 - 384 + j.val)) % 2^64 ∧
      72 ≤ (2^64 - (1504 - 752) + (1504 - 384 + j.val)) % 2^64 ∧
      96 ≤ (2^64 - (1504 - 848) + (1504 - 384 + j.val)) % 2^64 ∧
      640 ≤ (2^64 - (1504 - 1488) + (1504 - 384 + j.val)) % 2^64 ∧
      8 ≤ (2^64 - (1504 - 688) + (1504 - 384 + j.val)) % 2^64 ∧
      128 ≤ (2^64 - (1504 - 680) + (1504 - 384 + j.val)) % 2^64 ∧
      64 ≤ (2^64 - (1504 - 288) + (1504 - 384 + j.val)) % 2^64 ∧
      1 ≤ (2^64 - (1504 - 257) + (1504 - 384 + j.val)) % 2^64 := by decide +kernel
  dsimp only
  rw [depthDistance root 384 448 (by decide) (by decide), depthDistance root 384 424 (by decide) (by decide),
    depthDistance root 384 544 (by decide) (by decide), depthDistance root 384 752 (by decide) (by decide),
    depthDistance root 384 848 (by decide) (by decide), depthDistance root 384 1488 (by decide) (by decide),
    depthDistance root 384 688 (by decide) (by decide), depthDistance root 384 680 (by decide) (by decide),
    depthDistance root 384 288 (by decide) (by decide), depthDistance root 384 257 (by decide) (by decide)]
  exact table i

private theorem linkedSHAKeepsExpansionSlots {base : Word} (root : Word) (sha : Arm64.State)
    (shaSP : sha.sp = root - 448#64) (shaDst : sha.readReg64 .x1 = root - 288#64)
    (wrapper : WrapperPlacement base sha) (i : Fin 96) :
    let p := root - 384#64 + BitVec.ofNat 64 i.val
    (wrapperReturned sha).mem.cells p = sha.mem.cells p := by
  let p := root - 384#64 + BitVec.ofNat 64 i.val
  have room := expandDistances root i
  have save : sha.sp - 96#64 = root - 544#64 := by rw [shaSP, BitVec.sub_sub]; rfl
  have init : sha.sp - 304#64 = root - 752#64 := by rw [shaSP, BitVec.sub_sub]; rfl
  have update : sha.sp - 304#64 - 96#64 = root - 848#64 := by rw [init, BitVec.sub_sub]; rfl
  have block : sha.sp - 304#64 - 96#64 - 640#64 = root - 1488#64 := by rw [update, BitVec.sub_sub]; rfl
  have count : sha.sp - 304#64 + 64#64 = root - 688#64 := by
    rw [init, show 752#64 = 688#64 + 64#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have pad : sha.sp - 304#64 + 72#64 = root - 680#64 := by
    rw [init, show 752#64 = 680#64 + 72#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  exact seedWrapper_keepsOutside wrapper p
    ⟨save.symm ▸ room.2.2.1, init.symm ▸ room.2.2.2.1, update.symm ▸ room.2.2.2.2.1,
      block.symm ▸ room.2.2.2.2.2.1, count.symm ▸ room.2.2.2.2.2.2.1, pad.symm ▸ room.2.2.2.2.2.2.2.1,
      shaDst.symm ▸ room.2.2.2.2.2.2.2.2.1⟩

private theorem expandEntryKeepsSlots (windows : Bool) (root : Word) (entry : Arm64.State)
    (grants : SnapshotFrameGrant entry)
    (header : ExpandHeaderGrant (expandSaved entry))
    (payload : CoordinateSnapshotGrant (expandPayloadEntry entry) .x1 0 24)
    (eSP : entry.sp = root - 288#64) (i : Fin 96) :
    let p := root - 384#64 + BitVec.ofNat 64 i.val
    (expandSHAEntry windows entry).mem.cells p = (frameMem entry 96#64).cells p := by
  let p := root - 384#64 + BitVec.ofNat 64 i.val
  have room := expandDistances root i
  have first : entry.sp - 160#64 = root - 448#64 := by rw [eSP, BitVec.sub_sub]; rfl
  have copy : entry.sp - 160#64 + 24#64 = root - 424#64 := by
    rw [first, show 448#64 = 424#64 + 24#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have prefixResult := expandSHAEntry_afterSave windows entry grants.aligned grants.frameAligned grants.write
    header payload p (first.symm ▸ room.1) (copy.symm ▸ room.2.1)
  have saved : (expandSaved entry).mem = frameMem entry 96#64 := by
    unfold expandSaved expandSave
    rw [enter_caller entry _ grants.aligned grants.frameAligned grants.write]
    rfl
  exact prefixResult.trans (congrArg (fun m : Arm64.Memory => m.cells p) saved)

private theorem expandDigestShape (windows : Bool) (entry : Arm64.State) :
    expandDigest windows entry = wrapperReturned (expandSHAEntry windows entry) := rfl

private theorem expandClampedShape (windows : Bool) (entry : Arm64.State) :
    expandClamped windows entry = runDecoded expandClamp (expandDigest windows entry) := rfl

private theorem chainCells (a b c : Arm64.Memory) (p : Word)
    (ab : a.cells p = b.cells p) (bc : b.cells p = c.cells p) : a.cells p = c.cells p :=
  ab.trans bc

attribute [local irreducible] expandDigest expandClamped expandSHAEntry wrapperReturned

set_option maxRecDepth 8192 in
private theorem expandDigestSavedBytes (windows : Bool) {base : Word} (root : Word) (entry sha : Arm64.State)
    (frame : SnapshotFrameGrant entry) (header : ExpandHeaderGrant (expandSaved entry))
    (payload : CoordinateSnapshotGrant (expandPayloadEntry entry) .x1 0 24)
    (eSP : entry.sp = root - 288#64) (shaSP : sha.sp = root - 448#64)
    (shaDst : sha.readReg64 .x1 = root - 288#64) (wrapper : WrapperPlacement base sha)
    (start : expandSHAEntry windows entry = sha) (i : Fin 96) :
    let p := root - 384#64 + BitVec.ofNat 64 i.val
    (expandDigest windows entry).mem.cells p = (frameMem entry 96#64).cells p := by
  dsimp only
  rw [expandDigestShape, start]
  have shaKept := linkedSHAKeepsExpansionSlots root sha shaSP shaDst wrapper i
  have preSHA := expandEntryKeepsSlots windows root entry frame header payload eSP i
  dsimp only at shaKept preSHA
  rw [start] at preSHA
  exact shaKept.trans preSHA

private theorem clampKeepsSlots (root : Word) (digest : Arm64.State)
    (access : ClampAccess digest) (dst : clampOutput digest = root - 288#64) (off : Fin 96) :
    let p := root - 384#64 + BitVec.ofNat 64 off.val
    (runDecoded expandClamp digest).mem.cells p = digest.mem.cells p := by
  let p := root - 384#64 + BitVec.ofNat 64 off.val
  have room := expandDistances root off
  have offLo : p ≠ clampOutput digest := by
    intro same
    have h : 64 ≤ (p - (root - 288#64)).toNat := room.2.2.2.2.2.2.2.2.1
    rw [same, dst, BitVec.sub_self, BitVec.toNat_zero] at h
    omega
  have offHi : p ≠ clampOutput digest + 31#64 := by
    intro same
    have high : root - 288#64 + 31#64 = root - 257#64 := by
      rw [show 288#64 = 257#64 + 31#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
    have h : 1 ≤ (p - (root - 257#64)).toNat := room.2.2.2.2.2.2.2.2.2
    rw [same, dst, high, BitVec.sub_self, BitVec.toNat_zero] at h
    omega
  exact clamp_keepsOutside digest access p offLo offHi

private theorem expandSaveAddress (root : Word) (entry : Arm64.State) (sp : entry.sp = root - 288#64) :
    entry.sp - 96#64 = root - 384#64 := by rw [sp, BitVec.sub_sub]; rfl

private theorem expandClampedSavedBytes (windows : Bool) (root : Word) (entry digest : Arm64.State)
    (shape : expandDigest windows entry = digest)
    (access : ClampAccess digest) (dst : clampOutput digest = root - 288#64)
    (keep : ∀ i : Fin 96, digest.mem.cells (root - 384#64 + BitVec.ofNat 64 i.val) =
      (frameMem entry 96#64).cells (root - 384#64 + BitVec.ofNat 64 i.val)) (i : Fin 96) :
    (expandClamped windows entry).mem.cells (root - 384#64 + BitVec.ofNat 64 i.val) =
      (frameMem entry 96#64).cells (root - 384#64 + BitVec.ofNat 64 i.val) := by
  rw [expandClampedShape, shape]
  exact (clampKeepsSlots root digest access dst i).trans (keep i)

private theorem expandSavedWord (root : Word) (entry : Arm64.State) (m : Arm64.Memory)
    (eSP : entry.sp = root - 288#64)
    (keep : ∀ off : Fin 96, m.cells (root - 384#64 + BitVec.ofNat 64 off.val) =
      (frameMem entry 96#64).cells (root - 384#64 + BitVec.ofNat 64 off.val)) (i : Fin 12) :
    m.read64 (entry.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
      entry.readReg64 (savedRegister i.val) :=
  finalWordFromCells entry m (keptAtFrame _ _ _ _ (expandSaveAddress root entry eSP) keep) i

private theorem clamp_cursor (s : Arm64.State) (a : ClampAccess s) :
    (runDecoded expandClamp s).pc = s.pc + 28#64 ∧ (runDecoded expandClamp s).sp = s.sp ∧
      (runDecoded expandClamp s).status = s.status := by
  have low := clampLow_effect s a.low
  have high := clampHigh_effect (clampLowered s) a.high
  have pc : (runDecoded expandClamp s).pc = (clampLowered s).pc + 16#64 := high.pc
  have dest : (runDecoded expandClamp s).pc = s.pc + 28#64 := by
    rw [pc, low.pc, BitVec.add_assoc]
    rfl
  exact ⟨dest, high.stack.trans low.stack, high.status.trans low.status⟩

attribute [local semireducible] expandDigest expandClamped expandSHAEntry wrapperReturned

structure CallerExpandDigestStage (windows : Bool) (base : Word) (s : Arm64.State) : Prop where
  descriptor : CallerDescriptorPlacement windows s
  prefixResult : ExpandPrefixResult windows (base + 832#64) (publicKeyExpandEntry s)
  entryLive : (publicKeyExpandEntry s).status = .Running
  entryStack : (publicKeyExpandEntry s).sp = s.sp - 288#64
  shaStack : (callerSHAState windows s).sp = s.sp - 448#64
  shaOutput : (callerSHAState windows s).readReg64 .x1 = s.sp - 288#64
  shaText : (seedWrapperProgram (base + 832#64 + expandHashOffset windows)).CodeLoaded (callerSHAState windows s).mem
  digestText : (expandProgram windows (base + 832#64)).CodeLoaded (expandDigest windows (publicKeyExpandEntry s)).mem
  digestPC : (expandDigest windows (publicKeyExpandEntry s)).pc = base + 832#64 + 96#64
  digestStack : (expandDigest windows (publicKeyExpandEntry s)).sp = (callerSHAState windows s).sp
  digestLive : (expandDigest windows (publicKeyExpandEntry s)).status = .Running
  digestDst : clampOutput (expandDigest windows (publicKeyExpandEntry s)) = s.sp - 288#64
  path : LinkedPath s (expandDigest windows (publicKeyExpandEntry s))

set_option maxRecDepth 8192 in
theorem publicKey_expandDigestStage {windows : Bool} {base : Word} {s : Arm64.State} {seed : Vector UInt8 32}
    (call : PublicKeyEntryCall windows base s)
    (geometry : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1))
    (scope : ScopedPermissions (publicKeyScope windows base s) s.mem)
    (calleeText : (expandProgram windows (base + 832#64)).CodeLoaded s.mem)
    (shaText : (seedWrapperProgram (base + 832#64 + expandHashOffset windows)).CodeLoaded s.mem)
    (seedRead : ∀ i : Fin 4, s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (seedBytes : CallerSeedLoaded s seed)
    (wrapper : WrapperPlacement (base + 832#64 + expandHashOffset windows) (callerSHAState windows s)) :
    CallerExpandDigestStage windows base s := by
  let entry := publicKeyExpandEntry s
  let sha := callerSHAState windows s
  let digest := expandDigest windows entry
  let ep := base + 832#64
  have rootAlign := beq_iff_eq.mp call.aligned
  have bottom := subAligned s.sp 96 (by have := call.available; omega) (by decide) rootAlign
  have first := publicKey_linkedEntryEventsFromCaller call.entry call.running call.code call.aligned bottom
    call.available call.read call.stable call.write
  have entered : LinkedPath s entry := ⟨_, first.1⟩
  have entryText := first.1.keepsCode calleeText
  obtain ⟨desc, _⟩ := publicKey_descriptorPlacementFromEntry entered first.2.1 first.2.2 entryText geometry call.aligned
    bottom call.read call.stable call.write seedRead scope seedBytes
  have prefixResult := expand_prefixFromEntry desc.frame desc.header desc.payload first.2.1 first.2.2 entryText
  have rootFrame := publicKeySaved_effect s call.aligned bottom (fun i =>
    (publicKey_savedSlot_grants windows s call.available call.read call.stable call.write i).2)
  have eArgs := publicKeyExpand_arguments s
  have eSP := eArgs.2.2.2.1.trans rootFrame.1
  have eDst := eArgs.2.1.trans rootFrame.1
  have shaSP : sha.sp = s.sp - 448#64 := by rw [show sha.sp = _ from prefixResult.stack, eSP, BitVec.sub_sub]; rfl
  have shaDst := (expandSHAEntry_destination windows entry).1.trans eDst
  obtain ⟨events, toSHA⟩ := entered.trans prefixResult.path
  have readySHA := toSHA.keepsCode shaText
  have wrapperRun := seedWrapper_replays (ep + expandHashOffset windows) sha wrapper prefixResult.entry readySHA prefixResult.running
  have scopeProof : LinkedPath s digest := (show LinkedPath s sha from ⟨events, toSHA⟩).trans (seedWrapper_linked wrapperRun)
  obtain ⟨es, toDigest⟩ := scopeProof
  have digestText := toDigest.keepsCode calleeText
  have atCall := expandCall_effect windows ep (expandCallSite entry) prefixResult.sitePC
  have digestPC : digest.pc = ep + 96#64 := wrapperRun.abi.returns.trans atCall.link
  have digestDst : clampOutput digest = s.sp - 288#64 :=
    (wrapperRun.abi.registers ⟨2, by decide⟩).trans ((expandSHAEntry_destination windows entry).2.trans eDst)
  exact ⟨desc, prefixResult, first.2.2, eSP, shaSP, shaDst, readySHA, digestText, digestPC, wrapperRun.abi.stack,
    wrapperRun.abi.status.trans prefixResult.running, digestDst, ⟨es, toDigest⟩⟩

private theorem callerClampAccess {windows : Bool} {base : Word} {s digest : Arm64.State}
    (call : PublicKeyEntryCall windows base s) (path : LinkedPath s digest)
    (dst : clampOutput digest = s.sp - 288#64) : ClampAccess digest := by
  obtain ⟨_, ran⟩ := path
  have grants (off : Nat) (fits : off < 32) : ClampGrant digest (BitVec.ofNat 64 off) := by
    constructor
    · rw [dst, inStack s.sp 288 1216 (by decide), BitVec.add_assoc, ← BitVec.ofNat_add]
      apply ran.keepsReadable
      have initial := publicKey_stackGrants windows s call.available call.read call.stable call.write (1216 + off) 1 (by omega)
      cases windows <;> exact initial.1
    · rw [dst, inStack s.sp 288 1216 (by decide), BitVec.add_assoc, ← BitVec.ofNat_add]
      apply ran.keepsWritable
      have initial := publicKey_stackGrants windows s call.available call.read call.stable call.write (1216 + off) 1 (by omega)
      cases windows <;> exact initial.2
  exact clampFromInitial digest (grants 0 (by decide)) (grants 31 (by decide))

private theorem expandClampPath {windows : Bool} {base : Word} {digest : Arm64.State}
    (pc : digest.pc = base + 96#64) (loaded : (expandProgram windows base).CodeLoaded digest.mem)
    (live : digest.status = .Running) (access : ClampAccess digest) :
    LinkedPath digest (runDecoded expandClamp digest) := by
  have check := (expand_decodes windows).2.2.2.2.2.1
  obtain ⟨_, ran⟩ := fragment_replay check pc loaded ((clamp_cursor digest access).2.2.trans live)
  have forms : expandClamp.all linkedInstruction = true := by decide +kernel
  exact LinkedPath.from ran forms

private theorem callerExpandTailFrame {windows : Bool} {base : Word} {s entry tail : Arm64.State}
    (call : PublicKeyEntryCall windows base s) (path : LinkedPath s tail)
    (frameGrant : SnapshotFrameGrant entry) (eSP : entry.sp = s.sp - 288#64)
    (keep : ∀ i : Fin 96, tail.mem.cells (s.sp - 384#64 + BitVec.ofNat 64 i.val) =
      (frameMem entry 96#64).cells (s.sp - 384#64 + BitVec.ofNat 64 i.val))
    (saved : tail.sp = entry.sp - 96#64 - 64#64) (live : tail.status = entry.status) :
    ExpandTailFrame entry tail := by
  obtain ⟨_, ran⟩ := path
  refine ⟨frameGrant.frameAligned, ?_, expandSavedWord s.sp entry tail.mem eSP keep, saved, live⟩
  intro i
  rw [expandSaveAddress s.sp entry eSP, inStack s.sp 384 1120 (by decide), BitVec.add_assoc, ← BitVec.ofNat_add]
  apply ran.keepsReadable
  have grant := publicKey_stackGrants windows s call.available call.read call.stable call.write (1120 + 8 * i.val) 8
    (by have := i.isLt; omega)
  cases windows <;> exact grant.1

private theorem clampedCursor (windows : Bool) (entry : Arm64.State)
    (access : ClampAccess (expandDigest windows entry)) :
    (expandClamped windows entry).pc = (expandDigest windows entry).pc + 28#64 ∧
      (expandClamped windows entry).sp = (expandDigest windows entry).sp ∧
      (expandClamped windows entry).status = (expandDigest windows entry).status :=
  clamp_cursor _ access

private theorem callerSHAShape (windows : Bool) (s : Arm64.State) :
    expandSHAEntry windows (publicKeyExpandEntry s) = callerSHAState windows s := rfl

attribute [local irreducible] expandDigest expandClamped expandSHAEntry wrapperReturned publicKeyExpandEntry

private theorem tailFrameStack (out digest sha entry : Arm64.State)
    (one : out.sp = digest.sp) (two : digest.sp = sha.sp) (three : sha.sp = entry.sp - 160#64) :
    out.sp = entry.sp - 96#64 - 64#64 := by
  rw [one, two, three, BitVec.sub_sub]
  rfl

private theorem callerClampPath {windows : Bool} {base : Word} {s : Arm64.State}
    (stage : CallerExpandDigestStage windows base s)
    (clamp : ClampAccess (expandDigest windows (publicKeyExpandEntry s))) :
    LinkedPath s (expandClamped windows (publicKeyExpandEntry s)) := by
  rw [expandClampedShape]
  exact stage.path.trans (expandClampPath stage.digestPC stage.digestText stage.digestLive clamp)

private theorem callerClampKeepsSlots {windows : Bool} {base : Word} {s : Arm64.State}
    (stage : CallerExpandDigestStage windows base s)
    (wrapper : WrapperPlacement (base + 832#64 + expandHashOffset windows) (callerSHAState windows s))
    (clamp : ClampAccess (expandDigest windows (publicKeyExpandEntry s))) (i : Fin 96) :
    let p := s.sp - 384#64 + BitVec.ofNat 64 i.val
    (expandClamped windows (publicKeyExpandEntry s)).mem.cells p =
      (frameMem (publicKeyExpandEntry s) 96#64).cells p := by
  have desc := stage.descriptor
  have keep := expandDigestSavedBytes windows s.sp (publicKeyExpandEntry s) (callerSHAState windows s)
    desc.frame desc.header desc.payload stage.entryStack stage.shaStack stage.shaOutput wrapper (callerSHAShape windows s)
  exact expandClampedSavedBytes windows s.sp (publicKeyExpandEntry s) _ rfl clamp stage.digestDst keep i

private theorem callerClampStack {windows : Bool} {base : Word} {s : Arm64.State}
    (stage : CallerExpandDigestStage windows base s)
    (clamp : ClampAccess (expandDigest windows (publicKeyExpandEntry s))) :
    (expandClamped windows (publicKeyExpandEntry s)).sp = (publicKeyExpandEntry s).sp - 96#64 - 64#64 := by
  have shaSP := (congrArg Arm64.State.sp (callerSHAShape windows s)).symm.trans stage.prefixResult.stack
  exact tailFrameStack _ _ _ _ (clampedCursor windows (publicKeyExpandEntry s) clamp).2.1 stage.digestStack shaSP

set_option maxRecDepth 8192 in
private theorem publicKey_expandTailFrame {windows : Bool} {base : Word} {s : Arm64.State}
    (call : PublicKeyEntryCall windows base s) (stage : CallerExpandDigestStage windows base s)
    (wrapper : WrapperPlacement (base + 832#64 + expandHashOffset windows) (callerSHAState windows s))
    (clamp : ClampAccess (expandDigest windows (publicKeyExpandEntry s))) :
    ExpandTailFrame (publicKeyExpandEntry s) (expandClamped windows (publicKeyExpandEntry s)) := by
  have cursor := clampedCursor windows (publicKeyExpandEntry s) clamp
  have live := (cursor.2.2.trans stage.digestLive).trans stage.entryLive.symm
  exact callerExpandTailFrame call (callerClampPath stage clamp) stage.descriptor.frame stage.entryStack
    (callerClampKeepsSlots stage wrapper clamp) (callerClampStack stage clamp) live

set_option maxRecDepth 8192 in
theorem publicKey_expandPlacementFromDigest {windows : Bool} {base : Word} {s : Arm64.State}
    (call : PublicKeyEntryCall windows base s) (stage : CallerExpandDigestStage windows base s)
    (wrapper : WrapperPlacement (base + 832#64 + expandHashOffset windows) (callerSHAState windows s)) :
    ExpandTraceInvocation windows (base + 832#64) (publicKeyExpandEntry s) := by
  let entry := publicKeyExpandEntry s
  let ep := base + 832#64
  have desc := stage.descriptor
  have front := stage.prefixResult
  have clamp := callerClampAccess call stage.path stage.digestDst
  have frame := publicKey_expandTailFrame call stage wrapper clamp
  have cursor := clampedCursor windows entry clamp
  have tailPC : (expandClamped windows entry).pc = ep + 124#64 := by
    rw [cursor.1, stage.digestPC, BitVec.add_assoc]
    rfl
  have shaEq := (callerSHAShape windows s).symm
  have code : (seedWrapperProgram (ep + expandHashOffset windows)).CodeLoaded (expandSHAEntry windows entry).mem :=
    shaEq ▸ stage.shaText
  have place : WrapperPlacement (ep + expandHashOffset windows) (expandSHAEntry windows entry) := shaEq ▸ wrapper
  exact ⟨⟨front.savedLive, front.savedPC, front.headerLive, front.headerPC, front.payloadLive, front.payloadPC,
    front.siteLive, front.sitePC, code, place, stage.digestText, tailPC, frame⟩, desc.frame, desc.header, desc.payload⟩

theorem publicKey_expandPlacementFromWrapper {windows : Bool} {base : Word} {s : Arm64.State} {seed : Vector UInt8 32}
    (call : PublicKeyEntryCall windows base s)
    (geometry : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1))
    (scope : ScopedPermissions (publicKeyScope windows base s) s.mem)
    (calleeText : (expandProgram windows (base + 832#64)).CodeLoaded s.mem)
    (shaText : (seedWrapperProgram (base + 832#64 + expandHashOffset windows)).CodeLoaded s.mem)
    (seedRead : ∀ i : Fin 4, s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (seedBytes : CallerSeedLoaded s seed)
    (wrapper : WrapperPlacement (base + 832#64 + expandHashOffset windows) (callerSHAState windows s)) :
    ExpandTraceInvocation windows (base + 832#64) (publicKeyExpandEntry s) :=
  publicKey_expandPlacementFromDigest call
    (publicKey_expandDigestStage call geometry scope calleeText shaText seedRead seedBytes wrapper) wrapper

theorem publicKey_expandPlacementFromCaller {windows : Bool} {base : Word} {s : Arm64.State}
    {seed : Vector UInt8 32}
    (caller : PublicKeyEntryCall windows base s)
    (geometry : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1))
    (scope : ScopedPermissions (publicKeyScope windows base s) s.mem)
    (images : CallerSHAImages windows base s)
    (seedRead : ∀ i : Fin 4, s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (seedBytes : CallerSeedLoaded s seed)
    (ivRead : ∀ i < 8, s.mem.canRead (initHashAddress windows base + BitVec.ofNat 64 (8 * i)) 8 = true)
    (constants : CallerRoundTable windows base s) :
    ExpandTraceInvocation windows (base + 832#64) (publicKeyExpandEntry s) := by
  have wrapper := publicKey_shaWrapperFromCaller caller geometry scope images seedRead seedBytes ivRead constants
  exact publicKey_expandPlacementFromWrapper caller geometry scope images.expand images.wrapper seedRead seedBytes wrapper


end Crypto.Ed25519.PublicKey.ARM64
