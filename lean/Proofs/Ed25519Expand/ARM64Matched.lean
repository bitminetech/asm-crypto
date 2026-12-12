import Proofs.Ed25519Expand.ARM64TailTrace
import Proofs.Ed25519Expand.ReferenceBridge

namespace Crypto.Ed25519.Expand.ARM64

open Crypto.Reference.SHA512Block (Word hashSeed)
open Crypto.ARM64.Imported (runDecoded cells_write8_outside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells savedRegister)
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.Ed25519.PublicKey.ARM64
open Crypto.SHA512Blocks.ARM64.Caller

private abbrev shaBase (windows : LinkProfile) (base : Word) := base + expandHashOffset windows

structure MatchedEntry (windows : LinkProfile) (base : Word) (s : Arm64.State) (seed : Vector UInt8 32) where
  authority : Crypto.Baseline.Authority
  frame : SnapshotFrameGrant s
  header : ExpandHeaderGrant (expandSaved s)
  payload : CoordinateSnapshotGrant (expandPayloadEntry s) .x0 0 24
  pc : s.pc = base
  live : s.status = .Running
  text : (expandProgram windows base).CodeLoaded s.mem
  hash : CallerEntry (shaBase windows base) (expandSHAEntry windows s) (seedDescriptor seed) 56 authority
  physical : PhysicalSeedGrants (shaBase windows base) (expandSHAEntry windows s) seed
  endpoints : ∀ off ∈ ([0#64, 31#64] : List Word),
    s.mem.canRead (s.readReg64 .x1 + off) 1 = true ∧ s.mem.canWrite (s.readReg64 .x1 + off) 1 = true
  readSaved : ∀ i : Fin 12, s.mem.canRead (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  saveApart : ∀ (i : Fin 12) (j : Fin 8),
    ¬(callMemory (shaBase windows base) (expandSHAEntry windows s) 56).scope.exclusive
      (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val)
  outputApart : ∀ off : Fin 64, off.val ≠ 0 → off.val ≠ 31 →
    s.readReg64 .x1 + BitVec.ofNat 64 off.val ≠ s.readReg64 .x1 ∧
    s.readReg64 .x1 + BitVec.ofNat 64 off.val ≠ s.readReg64 .x1 + 31#64

private def restored (s : Arm64.State) := runDecoded expandRestore (runDecoded expandClamp s)

private theorem clampMem (s : Arm64.State) (p : ClampAccess s) :
    (runDecoded expandClamp s).mem = clampedMemory s := clamp_memory s p

private theorem finishAdmission {windows base s out seed events}
    (entry : MatchedEntry windows base s seed) (hash : ExpandHashResult windows s out seed)
    (native : LinkedReplay s events out)
    (preserved : ∀ p, ¬(callMemory (shaBase windows base) (expandSHAEntry windows s) 56).scope.exclusive p →
      out.mem.cells p = (expandSHAEntry windows s).mem.cells p)
    (prune : ClampAccess out) : ExpandRestoreGrant s (runDecoded expandClamp out) := by
  have output : clampOutput out = s.readReg64 .x1 :=
    (hash.abi.saved ⟨2, by decide⟩).trans (expandSHAEntry_destination windows s).2
  refine ⟨entry.frame.frameAligned, ?_, ?_⟩
  · intro i
    have before := native.keepsReadable _ 8 (entry.readSaved i)
    rw [clampMem out prune]
    unfold clampedMemory
    exact Crypto.ARM64.Imported.canRead_write8 _ _ _ _ _
      (Crypto.ARM64.Imported.canRead_write8 _ _ _ _ _ before)
  · intro i
    rw [← shaEntry_savedWord windows s entry.frame entry.header entry.payload i]
    apply read64_eq_of_cells
    intro j
    let p := s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
    have apart := entry.saveApart i j
    have inside (i : Fin 64) : (callMemory (shaBase windows base) (expandSHAEntry windows s) 56).digest.Contains
          (s.readReg64 .x1 + BitVec.ofNat 64 i.val) := by
      let mem := callMemory (shaBase windows base) (expandSHAEntry windows s) 56
      have bounds : mem.digest.Valid := entry.hash.memory.digestValid
      rw [← (expandSHAEntry_destination windows s).1]
      exact Crypto.ARM64.Imported.caller_region_contains_offset _ bounds _ i.isLt
    have first : p ≠ clampOutput out := by
      intro eq
      apply apart
      refine .inl ?_
      change (callMemory (shaBase windows base) (expandSHAEntry windows s) 56).digest.Contains p
      rw [eq, output]
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using inside ⟨0, by decide⟩
    have last : p ≠ clampOutput out + 31#64 := by
      intro eq
      apply apart
      refine .inl ?_
      change (callMemory (shaBase windows base) (expandSHAEntry windows s) 56).digest.Contains p
      rw [eq, output]
      exact inside ⟨31, by decide⟩
    change (runDecoded expandClamp out).mem.cells p = _
    rw [clampMem out prune]
    exact (cells_write8_outside _ _ _ _ last).trans
      ((cells_write8_outside _ _ _ _ first).trans (preserved p apart))

set_option maxHeartbeats 2500000 in
private theorem finishResult {windows base s out seed}
    (entry : MatchedEntry windows base s seed) (openings : ExpandPrefixResult windows base s)
    (hash : ExpandHashResult windows s out seed)
    (code : (expandProgram windows base).CodeLoaded out.mem)
    (prune : ClampAccess out) (restore : ExpandRestoreGrant s (runDecoded expandClamp out)) :
    OrdinaryABI s (restored out) ∧
      (∀ i : Fin 32, (restored out).mem.read8 (s.readReg64 .x1 + BitVec.ofNat 64 i.val) =
        (Crypto.Reference.Ed25519ExpandRFC.reference seed).1[i.val].toBitVec) ∧
      (∀ i : Fin 32, (restored out).mem.read8 (s.readReg64 .x1 + BitVec.ofNat 64 (32 + i.val)) =
        (Crypto.Reference.Ed25519ExpandRFC.reference seed).2[i.val].toBitVec) := by
  have finish := expand_finishRebound openings hash entry.live code prune restore
  have status := (Crypto.AES128CTR.ARM64.decoded_register_frame (· == 0)
    (expandClamp ++ expandRestore) out (by decide +kernel)).regs 0 (by decide)
  rw [Crypto.Poly1305.ARM64.run_append] at status
  have memory := expandRestore_memory s (runDecoded expandClamp out) restore
    (expandClamp_stack openings hash prune) ((expandClamp_live hash prune).trans entry.live.symm)
  have target : clampOutput out = s.readReg64 .x1 :=
    (hash.abi.saved ⟨2, by decide⟩).trans (expandSHAEntry_destination windows s).2
  refine ⟨⟨finish.stack, finish.returns, finish.registers, status.trans hash.abi.status, finish.live⟩, ?_, ?_⟩
  · intro i
    rw [rfc_agrees]
    exact finish.scalar i
  · intro i
    let j : Fin 64 := ⟨32 + i.val, by omega⟩
    have away := entry.outputApart j (by dsimp [j]; omega) (by dsimp [j]; omega)
    have pEq : s.readReg64 .x1 + BitVec.ofNat 64 (32 + i.val) = s.readReg64 .x1 + BitVec.ofNat 64 j.val := rfl
    change (runDecoded expandRestore (runDecoded expandClamp out)).mem.read8 _ = _
    rw [memory, clampMem out prune, pEq]
    let address := s.readReg64 .x1 + BitVec.ofNat 64 j.val
    have kept : (clampedMemory out).cells address = out.mem.cells address := by
      unfold clampedMemory
      apply Eq.trans (cells_write8_outside _ _ _ _ _)
      · exact cells_write8_outside _ _ _ _ (target.symm ▸ away.1)
      · exact target.symm ▸ away.2
    rw [read8_of_cell _ kept, hash.digest j, rfc_agrees]
    change (hashSeed seed)[j.val].toBitVec =
      (Vector.ofFn fun k : Fin 32 => (hashSeed seed)[32 + k.val]!)[i.val].toBitVec
    simp only [Vector.getElem_ofFn, j]
    rw [getElem!_pos]

structure MatchedResult (s out : Arm64.State) (seed : Vector UInt8 32) : Prop where
  abi : OrdinaryABI s out
  scalar : ∀ i : Fin 32, out.mem.read8 (s.readReg64 .x1 + BitVec.ofNat 64 i.val) =
    (Crypto.Reference.Ed25519ExpandRFC.reference seed).1[i.val].toBitVec
  noncePrefix : ∀ i : Fin 32, out.mem.read8 (s.readReg64 .x1 + BitVec.ofNat 64 (32 + i.val)) =
    (Crypto.Reference.Ed25519ExpandRFC.reference seed).2[i.val].toBitVec

set_option maxRecDepth 8192 in
theorem expand_matched {windows base s t left right}
    (a : MatchedEntry windows base s left) (b : MatchedEntry windows base t right)
    (sp : s.sp = t.sp) (source : s.readReg64 .x0 = t.readReg64 .x0)
    (destination : s.readReg64 .x1 = t.readReg64 .x1) (link : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ es u v, LinkedReplay s es u ∧ LinkedReplay t es v ∧
      MatchedResult s u left ∧ MatchedResult t v right ∧ es.length ≤ 35393 := by
  have openA := expand_prefixFromEntry a.frame a.header a.payload a.pc a.live a.text
  have openB := expand_prefixFromEntry b.frame b.header b.payload b.pc b.live b.text
  obtain ⟨front, preA, preB, preCount⟩ := expandPrefix_uniform openA openB
    a.frame b.frame a.payload b.payload a.pc b.pc a.text b.text sp source
  have childStack := openA.stack.trans ((congrArg (fun p => p - 160#64) sp).trans openB.stack.symm)
  have childLink := (expandCall_effect windows base (expandCallSite s) openA.sitePC).link.trans
    (expandCall_effect windows base (expandCallSite t) openB.sitePC).link.symm
  obtain ⟨mid, outA, outB, hashA, hashB, savesA, savesB, hashCount⟩ :=
    physicalSeed_uniform a.hash b.hash a.physical b.physical childStack
      (openA.descriptor.trans (childStack.trans openB.descriptor.symm))
      (openA.destination.trans (destination.trans openB.destination.symm)) childLink
  have dig {start out seed es} (opening : ExpandPrefixResult windows base start)
      (result : ParentSeedResult (expandSHAEntry windows start) out seed es) :
      ExpandHashResult windows start out seed :=
    ⟨opening.path.trans ⟨es, result.native⟩, result.abi,
      fun i => (congrArg (fun p => out.mem.read8 (p + BitVec.ofNat 64 i.val)) opening.destination).symm.trans (result.digest i)⟩
  have sumA := dig openA hashA
  have sumB := dig openB hashB
  have startA := preA.append hashA.native
  have startB := preB.append hashB.native
  have pruneA := clampGrants sumA a.endpoints
  have pruneB := clampGrants sumB b.endpoints
  have restoreA := finishAdmission a sumA startA savesA pruneA
  have restoreB := finishAdmission b sumB startB savesB pruneB
  have textA := startA.keepsCode a.text
  have textB := startB.keepsCode b.text
  obtain ⟨ending, leaveA, leaveB, leaveCount⟩ := expandTail_uniform openA openB sumA sumB
    pruneA pruneB restoreA restoreB textA textB a.live b.live sp destination link
  obtain ⟨abiA, scalarA, prefixA⟩ := finishResult a openA sumA textA pruneA restoreA
  obtain ⟨abiB, scalarB, prefixB⟩ := finishResult b openB sumB textB pruneB restoreB
  exact ⟨_, _, _, startA.append leaveA, startB.append leaveB,
    ⟨abiA, scalarA, prefixA⟩, ⟨abiB, scalarB, prefixB⟩, by
      simp only [List.length_append]; omega⟩

end Crypto.Ed25519.Expand.ARM64
