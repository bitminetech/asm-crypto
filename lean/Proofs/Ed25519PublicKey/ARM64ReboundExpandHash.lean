import Proofs.Ed25519PublicKey.ARM64ReboundSeedLayout
import Proofs.HMACSHA256.ARM64FinishResources
import Proofs.Ed25519PublicKey.ARM64ReboundSeedPhysical

namespace Crypto.Ed25519.PublicKey.ARM64.Rebound

open Crypto.Reference.SHA512Block (Word hashSeed)
open Crypto.Baseline (Authority Region)
open Crypto.SHA512Blocks.ARM64.Caller
open Crypto.HMACSHA256 (stackRegion stackRegion_aligned)
open Crypto.HMACSHA256.ARM64 (stack_mask)
open Crypto.ARM64.Imported (SameOctetsOn)

abbrev hashBase (windows : Bool) (expandBase : Word) := expandBase + expandHashOffset windows

structure ExpandInvocationGeometry (root : Word) (s : Arm64.State) : Prop where
  stack : s.sp = root - 288#64
  output : s.readReg64 .x0 = root - 288#64
  aligned : root.toNat % 16 = 0
  stackSpace : 1504 ≤ root.toNat

theorem shaLayout {windows expandBase root s} (replayed : ExpandPrefixResult windows expandBase s)
    (entry : ExpandInvocationGeometry root s)
    (imageValid : (callMemory (hashBase windows expandBase) (expandSHAEntry windows s) 56).image.Valid)
    (apart : (stackRegion root 1504).Disjoint
      (callMemory (hashBase windows expandBase) (expandSHAEntry windows s) 56).image) :
    ExpandSeedLayout root (hashBase windows expandBase) (expandSHAEntry windows s) := by
  have stack : (expandSHAEntry windows s).sp = root - 448#64 := by
    rw [replayed.stack, entry.stack, BitVec.sub_sub]
    rfl
  have aligned : (expandSHAEntry windows s).spAligned = true := by
    apply beq_iff_eq.mpr
    change (expandSHAEntry windows s).sp &&& 15#64 = 0#64
    rw [stack]
    apply stack_mask
    exact stackRegion_aligned root 448 entry.aligned (by decide) (Nat.le_trans (by decide) entry.stackSpace)
  have outputAligned : (root - 288#64).toNat % 8 = 0 := by
    have eq : (root - 288#64).toNat % 16 = 0 :=
      stackRegion_aligned root 288 entry.aligned (by decide) (Nat.le_trans (by decide) entry.stackSpace)
    omega
  exact ⟨stack, replayed.descriptor, replayed.destination.trans entry.output, entry.stackSpace, aligned,
    outputAligned, imageValid, apart⟩

structure ExpandHashResult (windows : Bool) (s out : Arm64.State) (seed : Vector UInt8 32) : Prop where
  path : LinkedPath s out
  abi : OrdinaryABI (expandSHAEntry windows s) out
  digest : ∀ i : Fin 64, out.mem.read8 (s.readReg64 .x0 + BitVec.ofNat 64 i.val) = (hashSeed seed)[i.val].toBitVec

set_option maxRecDepth 8192 in
theorem expand_hashFramed {windows expandBase root s seed authority}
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
        ∀ e ∈ events, ∀ a ∈ e.accesses, a.Allowed (expandSHAEntry windows s).mem) :
    ∃ out, ExpandHashResult windows s out seed ∧
      ∀ p, ¬(callMemory (hashBase windows expandBase) (expandSHAEntry windows s) 56).scope.exclusive p →
        out.mem.cells p = (expandSHAEntry windows s).mem.cells p := by
  have replayed := expand_prefixFromEntry frame header payload pc live image
  have layout := shaLayout replayed entry shaValid apart
  have encoded := actualSeedDescriptor windows s seed header payload seedBytes
  have call := layout.admit grants encoded shaImage replayed.entry replayed.running
  obtain ⟨events, out, result, keeps⟩ := reboundSeed_inParentAtAccesses _ _ seed authority call (fun _ _ => rfl) (fetch call) (data call)
  refine ⟨out, ⟨replayed.path.trans ⟨events, result.native⟩, result.abi, fun i => ?_⟩, keeps⟩
  exact (congrArg (fun p => out.mem.read8 (p + BitVec.ofNat 64 i.val)) replayed.destination).symm.trans (result.digest i)

set_option maxRecDepth 8192 in
theorem expand_hashPhysical {windows expandBase root s seed authority}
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
    (physical : PhysicalSeedGrants (hashBase windows expandBase) (expandSHAEntry windows s) seed) :
    ∃ out, ExpandHashResult windows s out seed ∧
      ∀ p, ¬(callMemory (hashBase windows expandBase) (expandSHAEntry windows s) 56).scope.exclusive p →
        out.mem.cells p = (expandSHAEntry windows s).mem.cells p := by
  have replayed := expand_prefixFromEntry frame header payload pc live image
  have layout := shaLayout replayed entry shaValid apart
  have encoded := actualSeedDescriptor windows s seed header payload seedBytes
  have call := layout.admit grants encoded shaImage replayed.entry replayed.running
  obtain ⟨events, out, result, keeps⟩ := reboundSeed_inPhysicalParent _ _ seed authority call physical
  refine ⟨out, ⟨replayed.path.trans ⟨events, result.native⟩, result.abi, fun i => ?_⟩, keeps⟩
  exact (congrArg (fun p => out.mem.read8 (p + BitVec.ofNat 64 i.val)) replayed.destination).symm.trans (result.digest i)

end Crypto.Ed25519.PublicKey.ARM64.Rebound
