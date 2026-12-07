import Proofs.AES128CTR.ARM64Registers
import Proofs.Ed25519PublicKey.ARM64PointResources
import Proofs.Ed25519PublicKey.ARM64MulResultGeometry
import Proofs.Ed25519PublicKey.ARM64ReboundRootOpen
import Proofs.Ed25519PublicKey.ARM64ReboundRootLiterals
import Proofs.Ed25519PublicKey.ARM64SnapshotRead

namespace Crypto.Ed25519.PublicKey.ARM64.Rebound

open Crypto.Reference.SHA512Block (Word)
open Crypto.ARM64.Imported (runDecoded caller_region_contains_offset)
open Crypto.Baseline (Authority BorrowScope Region)
open Crypto.Ed25519.PublicKey (CallerGeometry LinkedLiteral literalRegion seedRegion)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells)
open Crypto.SHA512Blocks.ARM64.Caller (LinkedImage callMemory)

structure RootExpansionMemory (windows : Bool) (base : Word) (scope : BorrowScope) (root : Arm64.State)
    (seed : Vector UInt8 32) : Prop where
  rootEntry : RootOpenMemory base root
  geometry : CallerGeometry (reboundProfile windows) base root.sp (root.readReg64 .x0) (root.readReg64 .x1)
  permissions : ScopedPermissions scope root.mem
  protectedSeed : ∀ i : Fin 32, ¬scope.exclusive (root.readReg64 .x0 + BitVec.ofNat 64 i.val)
  space : 1504 ≤ root.sp.toNat
  aligned : root.sp &&& 15#64 = 0#64
  alignedNat : root.sp.toNat % 16 = 0
  stack : PointStackGrants root.sp root
  stackRead : ∀ p, (stackRegion root.sp 1504).Contains p → root.mem.canRead p 1 = true
  stackWrite : ∀ p, (stackRegion root.sp 1504).Contains p → ((root.mem.perm p).w && !(root.mem.perm p).x) = true
  seedRead : ∀ i : Fin 4, root.mem.canRead (root.readReg64 .x0 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  seedBytes : ∀ i : Fin 32, root.mem.read8 (root.readReg64 .x0 + BitVec.ofNat 64 i.val) = seed[i.val].toBitVec
  code : (expandProgram windows (base + 832#64)).CodeLoaded root.mem
  shaImage : LinkedImage (hashBase windows (base + 832#64)) root.mem
  shaValid : (⟨hashBase windows (base + 832#64), 2352⟩ : Region).Valid
  shaStack : (stackRegion root.sp 1504).Disjoint ⟨hashBase windows (base + 832#64), 2352⟩
  shaReadable : ∀ pool : LinkedLiteral, ∀ p, (literalRegion (reboundProfile windows) base pool).Contains p →
    root.mem.canRead p 1 = true
  shaLiteralOutside : ∀ i : Fin 712, ¬scope.exclusive
    (hashBase windows (base + 832#64) + 1640#64 + BitVec.ofNat 64 i.val)

private theorem savedSeedPointer (s : Arm64.State) : (expandSaved s).readReg64 .x1 = s.readReg64 .x1 :=
  (Crypto.AES128CTR.ARM64.decoded_register_frame (· == 1) expandSave s (by decide +kernel)).regs 1 (by decide)

structure ReboundDescriptor (windows : Bool) (base : Word) (s : Arm64.State)
    (seed : Vector UInt8 32) : Prop where
  frame : SnapshotFrameGrant (rootExpandEntry s)
  header : ExpandHeaderGrant (expandSaved (rootExpandEntry s))
  payload : CoordinateSnapshotGrant (expandPayloadEntry (rootExpandEntry s)) .x1 0 24
  bytes : ∀ i : Fin 32, let p := expandPayloadEntry (rootExpandEntry s)
    p.mem.read8 (p.readReg64 .x1 + BitVec.ofNat 64 i.val) = seed[i.val].toBitVec

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3300000 in
theorem reboundDescriptor {windows base scope s seed}
    (mem : RootExpansionMemory windows base scope s seed) :
    ReboundDescriptor windows base s seed := by
  let entry := rootExpandEntry s
  let saved := expandSaved entry
  let payload := expandPayloadEntry entry
  have opened := root_open mem.rootEntry
  obtain ⟨_, rootRun⟩ := opened.path
  have code := rootRun.keepsCode mem.code
  have frameSource := (snapshotFrame_fromStack 288 mem.space mem.aligned (by decide) (by decide)
    opened.stack (mem.stack.transport opened.path)).1
  have frame : SnapshotFrameGrant entry := ⟨frameSource.aligned, frameSource.frameAligned, frameSource.write⟩
  have sp : saved.sp = s.sp - 448#64 := by
    rw [show saved.sp = _ from expandSaved_sp entry frame, opened.stack, BitVec.sub_sub]
    rfl
  obtain ⟨saveRun, pc, live⟩ :=
    expand_linkedSaveFromCaller opened.pc opened.live code frame.aligned frame.frameAligned frame.write
  have afterSave := mem.stack.transport (opened.path.trans saveRun.linked)
  have head : ExpandHeaderGrant saved := by
    constructor
    · unfold Arm64.State.spAligned
      rw [sp]
      exact beq_iff_eq.mpr (subAligned s.sp 448 (by have := mem.space; omega) (by decide) mem.aligned)
    · intro i
      rw [sp, inStack s.sp 448 1056 (by decide)]
      have access := (afterSave (1056 + 8 * i.val) (by have := i.isLt; omega)).2
      rw [BitVec.ofNat_add, ← BitVec.add_assoc] at access
      exact access
  have header := expandHeader_effect saved head
  have reported := expandPayloadEntry_effect entry
  have ptr : payload.readReg64 .x15 = s.sp - 448#64 := reported.2.1.trans (header.1.trans sp)
  have src : payload.readReg64 .x1 = s.readReg64 .x0 :=
    reported.2.2.1.trans (header.2.1.trans ((savedSeedPointer entry).trans opened.source))
  obtain ⟨headerSteps, _, _⟩ := expand_linkedHeaderFromCaller pc live (saveRun.keepCode code) head
  have headerPath := opened.path.trans (saveRun.linked.trans headerSteps.linked)
  have afterHeader := mem.stack.transport headerPath
  obtain ⟨_, trace⟩ := headerPath
  have grants : CoordinateSnapshotGrant payload .x1 0 24 := by
    constructor
    · intro i
      rw [snapshotSrc, src, show (BitVec.ofNat 12 0).zeroExtend 64 = 0#64 from rfl, BitVec.add_zero,
        show payload.mem = _ from reported.2.2.2]
      exact trace.keepsReadable _ 8 (mem.seedRead i)
    · intro i
      rw [snapshotDst, ptr, show (BitVec.ofNat 12 24).zeroExtend 64 = 24#64 from rfl,
        inStack s.sp 448 1056 (by decide), show payload.mem = _ from reported.2.2.2]
      have access := (afterHeader (1056 + 24 + 8 * i.val) (by have := i.isLt; omega)).2
      rw [BitVec.ofNat_add, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc] at access
      exact access
  refine ⟨frame, head, grants, fun i => ?_⟩
  change payload.mem.read8 (payload.readReg64 .x1 + BitVec.ofNat 64 i.val) = _
  rw [src, show payload.mem = _ from reported.2.2.2]
  have unchanged := trace.frame_outside_exclusive mem.permissions _ (mem.protectedSeed i)
  unfold Arm64.Memory.read8
  rw [unchanged]
  exact mem.seedBytes i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem linkedSHAImage {pc : Word} {s out : Arm64.State} {events} {scope : BorrowScope}
    (code : LinkedImage pc s.mem) (physical : ScopedPermissions scope s.mem)
    (literal : ∀ i : Fin 712, ¬scope.exclusive (pc + 1640#64 + BitVec.ofNat 64 i.val))
    (path : LinkedReplay s events out) : LinkedImage pc out.mem := by
  have noWrite (offset : Nat) (j : Fin 8) (fits : offset + 8 ≤ 712) :
      ¬scope.exclusive (pc + 1640#64 + BitVec.ofNat 64 offset + BitVec.ofNat 64 j.val) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact literal ⟨offset + j.val, by have := j.isLt; omega⟩
  have load (offset : Nat) (fits : offset + 8 ≤ 712) :
      out.mem.read64 (pc + 1640#64 + BitVec.ofNat 64 offset) =
      s.mem.read64 (pc + 1640#64 + BitVec.ofNat 64 offset) :=
    read64_eq_of_cells _ (fun j => path.frame_outside_exclusive physical _ (noWrite offset j fits))
  refine ⟨path.keepsCode code.wrapper, path.keepsCode code.init, path.keepsCode code.update, path.keepsCode code.final,
    path.keepsCode code.blocks, ?_, ?_, ?_⟩
  · intro i
    have pos : pc + 2280#64 + BitVec.ofNat 64 (8 * i.val) = pc + 1640#64 + BitVec.ofNat 64 (640 + 8 * i.val) := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc,
        show pc + 2280#64 = pc + 1640#64 + BitVec.ofNat 64 640 from BitVec.add_assoc pc 1640#64 640#64 |>.symm]
    exact (congrArg out.mem.read64 pos).trans ((load _ (by have := i.isLt; omega)).trans
      ((congrArg s.mem.read64 pos.symm).trans (code.initial i)))
  · have pos : pc + 2344#64 = pc + 1640#64 + BitVec.ofNat 64 704 :=
      (BitVec.add_assoc pc 1640#64 704#64).symm
    exact (congrArg out.mem.read64 pos).trans ((load 704 (by decide)).trans
      ((congrArg s.mem.read64 pos.symm).trans code.singleBlock))
  · intro i
    exact (load _ (by have := i.isLt; omega)).trans (code.constants i)

def expandAuthority (root pc : Word) : Authority :=
  ⟨fun p => (stackRegion root 1504).Contains p ∨ (⟨pc, 2352⟩ : Region).Contains p,
    (stackRegion root 1504).Contains, (⟨pc, 2352⟩ : Region).Contains⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3300000 in
theorem reboundRootExpansion {windows base scope s seed}
    (mem : RootExpansionMemory windows base scope s seed) :
    PhysicalExpandCall windows (base + 832#64) s.sp (rootExpandEntry s) seed
      (expandAuthority s.sp (hashBase windows (base + 832#64))) := by
  let ex := rootExpandEntry s
  let hb := hashBase windows (base + 832#64)
  have opened := root_open mem.rootEntry
  obtain ⟨_, ran⟩ := opened.path
  have code := ran.keepsCode mem.code
  have preview := reboundDescriptor mem
  have setup := expand_prefixFromEntry preview.frame preview.header preview.payload opened.pc opened.live code
  obtain ⟨_, ranPrefix⟩ := setup.path
  have shaImage := linkedSHAImage mem.shaImage mem.permissions mem.shaLiteralOutside (ran.append ranPrefix)
  have entry : ExpandInvocationGeometry s.sp ex := ⟨opened.stack, opened.target, mem.alignedNat, mem.space⟩
  have authority : ExpandSeedAuthority s.sp hb (expandSHAEntry windows ex) (expandAuthority s.sp hb) :=
    ⟨fun _ => Or.inl, fun _ x => x, fun _ => Or.inr, fun _ x _ => x⟩
  have phys := expand_physicalGrants entry preview.frame preview.header preview.payload preview.bytes opened.pc opened.live
    code mem.shaValid mem.shaStack authority shaImage
    (fun p h => ran.keepsReadable p 1 (mem.stackRead p h))
    (fun p h => by rw [ran.keepsPermissions p]; exact mem.stackWrite p h)
    (fun i h => ran.keepsReadable _ 1 (rootSHARead mem.geometry mem.shaReadable i h))
  have stackValid := Crypto.HMACSHA256.stackRegion_valid s.sp 1504 mem.space
  have clamp (p : Word) (inside : (stackRegion s.sp 1504).Contains p) :
      ex.mem.canRead p 1 = true ∧ ex.mem.canWrite p 1 = true := by
    refine ⟨ran.keepsReadable p 1 (mem.stackRead p inside), ?_⟩
    change ex.mem.allPerm (fun p => p.w && !p.x) _ _ = true
    apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
    intro j h
    have zero : j = 0 := by omega
    subst j
    change ((ex.mem.perm (p + BitVec.ofNat 64 0)).w && !(ex.mem.perm (p + BitVec.ofNat 64 0)).x) = true
    simp only [BitVec.add_zero, show BitVec.ofNat 64 0 = 0#64 from rfl]
    rw [show ex.mem.perm p = s.mem.perm p from ran.keepsPermissions p]
    exact mem.stackWrite p inside
  refine ⟨entry, preview.frame, preview.header, preview.payload, preview.bytes, opened.pc, opened.live,
    code, mem.shaValid, mem.shaStack, authority, shaImage, phys, ?_, ?_⟩
  · intro off listed
    rcases List.mem_cons.mp listed with rfl | high
    · rw [opened.target, BitVec.add_zero, inStack s.sp 288 1216 (by decide)]
      exact clamp _ (caller_region_contains_offset _ stackValid 1216 (by change 1216 < 1504; decide))
    · have eq : off = 31#64 := by simpa using high
      subst off
      rw [opened.target, inStack s.sp 288 1216 (by decide), BitVec.add_assoc]
      exact clamp _ (caller_region_contains_offset _ stackValid 1247 (by change 1247 < 1504; decide))
  · intro i
    rw [opened.stack, BitVec.sub_sub, show 288#64 + 96#64 = 384#64 from rfl, inStack s.sp 384 1120 (by decide), BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (mem.stack.transport opened.path _ (by have := i.isLt; omega)).1

end Crypto.Ed25519.PublicKey.ARM64.Rebound
