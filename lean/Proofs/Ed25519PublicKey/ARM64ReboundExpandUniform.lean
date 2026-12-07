import Proofs.Ed25519PublicKey.ARM64ReboundSeedUniform
import Proofs.Ed25519PublicKey.ARM64ReboundExpandTailUniform

namespace Crypto.Ed25519.PublicKey.ARM64.Rebound

open Crypto.Reference.SHA512Block (Word)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Baseline (Authority)
open Crypto.SHA512Blocks.ARM64.Caller (callMemory CallerEntry LinkedImage)
open Crypto.HMACSHA256 (stackRegion)

structure PhysicalExpandCall (windows : Bool) (base root : Word) (s : Arm64.State)
    (seed : Vector UInt8 32) (authority : Authority) : Prop where
  entry : ExpandInvocationGeometry root s
  frame : SnapshotFrameGrant s
  header : ExpandHeaderGrant (expandSaved s)
  payload : CoordinateSnapshotGrant (expandPayloadEntry s) .x1 0 24
  seedBytes : ∀ i : Fin 32, (expandPayloadEntry s).mem.read8
    ((expandPayloadEntry s).readReg64 .x1 + BitVec.ofNat 64 i.val) = seed[i.val].toBitVec
  pc : s.pc = base
  live : s.status = .Running
  image : (expandProgram windows base).CodeLoaded s.mem
  shaValid : (callMemory (hashBase windows base) (expandSHAEntry windows s) 56).image.Valid
  apart : (stackRegion root 1504).Disjoint (callMemory (hashBase windows base) (expandSHAEntry windows s) 56).image
  authorityGrants : ExpandSeedAuthority root (hashBase windows base) (expandSHAEntry windows s) authority
  shaImage : LinkedImage (hashBase windows base) (expandSHAEntry windows s).mem
  physical : PhysicalSeedGrants (hashBase windows base) (expandSHAEntry windows s) seed
  prune : ∀ offset ∈ ([0#64, 31#64] : List Word),
    s.mem.canRead (s.readReg64 .x0 + offset) 1 = true ∧ s.mem.canWrite (s.readReg64 .x0 + offset) 1 = true
  saved : ∀ i : Fin 12, s.mem.canRead (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true

set_option maxRecDepth 8192 in
theorem expand_uniformPhysical {windows : Bool} {base root : Word} {s t : Arm64.State}
    {seedA seedB : Vector UInt8 32} {authA authB : Authority}
    (a : PhysicalExpandCall windows base root s seedA authA)
    (b : PhysicalExpandCall windows base root t seedB authB)
    (src : s.readReg64 .x1 = t.readReg64 .x1) (lr : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ es outA outB, LinkedReplay s es outA ∧ LinkedReplay t es outB ∧
      ExpandResult s outA seedA ∧ ExpandResult t outB seedB ∧
      KeepsRootSave root s outA ∧ KeepsRootSave root t outB ∧ es.length ≤ 35393 := by
  have sp := a.entry.stack.trans b.entry.stack.symm
  have dst := a.entry.output.trans b.entry.output.symm
  have prefixA := expand_prefixFromEntry a.frame a.header a.payload a.pc a.live a.image
  have prefixB := expand_prefixFromEntry b.frame b.header b.payload b.pc b.live b.image
  have layoutA := shaLayout prefixA a.entry a.shaValid a.apart
  have layoutB := shaLayout prefixB b.entry b.shaValid b.apart
  have callA := layoutA.admit a.authorityGrants (actualSeedDescriptor windows s seedA a.header a.payload a.seedBytes)
    a.shaImage prefixA.entry prefixA.running
  have callB := layoutB.admit b.authorityGrants (actualSeedDescriptor windows t seedB b.header b.payload b.seedBytes)
    b.shaImage prefixB.entry prefixB.running
  have sameSP := prefixA.stack.trans ((congrArg (· - 160#64) sp).trans prefixB.stack.symm)
  have sameDescriptor := prefixA.descriptor.trans (sameSP.trans prefixB.descriptor.symm)
  have sameOutput := prefixA.destination.trans (dst.trans prefixB.destination.symm)
  have sameLink := (expandCall_effect windows base (expandCallSite s) prefixA.sitePC).link.trans
    (expandCall_effect windows base (expandCallSite t) prefixB.sitePC).link.symm
  obtain ⟨before, setupA, setupB, beforeBound⟩ := expandPrefix_uniform prefixA prefixB a.frame b.frame
    a.payload b.payload a.pc b.pc a.image b.image sp src
  obtain ⟨middle, hashA, hashB, realA, realB, keepA, keepB, midBound⟩ := physicalSeed_uniform callA callB
    a.physical b.physical sameSP sameDescriptor sameOutput sameLink
  have throughA := setupA.append realA.native
  have throughB := setupB.append realB.native
  have resultA : ExpandHashResult windows s hashA seedA := ⟨⟨_, throughA⟩, realA.abi, fun i =>
    (congrArg (fun p : Word => hashA.mem.read8 (p + BitVec.ofNat 64 i.val)) prefixA.destination).symm.trans
      (realA.digest i)⟩
  have resultB : ExpandHashResult windows t hashB seedB := ⟨⟨_, throughB⟩, realB.abi, fun i =>
    (congrArg (fun p : Word => hashB.mem.read8 (p + BitVec.ofNat 64 i.val)) prefixB.destination).symm.trans
      (realB.digest i)⟩
  have pruneA := clampGrants resultA a.prune
  have pruneB := clampGrants resultB b.prune
  have restoreA := restoreGrantFromDigest a.entry a.frame a.header a.payload resultA pruneA layoutA keepA a.saved
  have restoreB := restoreGrantFromDigest b.entry b.frame b.header b.payload resultB pruneB layoutB keepB b.saved
  have textA := throughA.keepsCode a.image
  have textB := throughB.keepsCode b.image
  obtain ⟨after, tailA, tailB, afterBound⟩ := expandTail_uniform prefixA prefixB resultA resultB
    pruneA pruneB restoreA restoreB textA textB a.live b.live sp dst lr
  have savedA : KeepsRootSave root s (runDecoded expandRestore (runDecoded expandClamp hashA)) :=
    fun i => (congrArg (fun m : Arm64.Memory => m.cells _) (expandRestore_memory s _ restoreA
      (expandClamp_stack prefixA resultA pruneA) ((expandClamp_live resultA pruneA).trans a.live.symm))).trans
      (expandHash_keepsRootSave a.entry a.frame a.header a.payload resultA layoutA keepA pruneA i)
  have savedB : KeepsRootSave root t (runDecoded expandRestore (runDecoded expandClamp hashB)) :=
    fun i => (congrArg (fun m : Arm64.Memory => m.cells _) (expandRestore_memory t _ restoreB
      (expandClamp_stack prefixB resultB pruneB) ((expandClamp_live resultB pruneB).trans b.live.symm))).trans
      (expandHash_keepsRootSave b.entry b.frame b.header b.payload resultB layoutB keepB pruneB i)
  exact ⟨before ++ middle ++ after, _, _, throughA.append tailA, throughB.append tailB,
    expand_finishRebound prefixA resultA a.live textA pruneA restoreA,
    expand_finishRebound prefixB resultB b.live textB pruneB restoreB,
    savedA, savedB, by simp only [List.length_append]; omega⟩

end Crypto.Ed25519.PublicKey.ARM64.Rebound
