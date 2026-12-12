import Proofs.Ed25519Sign.ARM64RootMemory
import Proofs.Ed25519Sign.ReferenceBridge

namespace Crypto.Ed25519.Sign.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.Ed25519HashRFC (reference)
open Crypto.Ed25519.ScalarReduce.ARM64 (blockAt)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.Poly1305.ARM64 (NativeABIFields)
open Crypto.Ed25519.PointEncode.ARM64 (platformCompose)

def reduceSlot : HashSlot → Reduce.Slot
  | .nonce => .nonce
  | .challenge => .challenge

def afterReduction : HashSlot → Nat
  | .nonce => stageStart .nonceMultiply
  | .challenge => stageStart .challengeMultiply

def hashWrites (slot : HashSlot) (root p : Word) : Prop :=
  (regionSlice (localFrame root) 128 1088).Contains p ∨
  (regionSlice (localFrame root) (1216 + slot.digestOffset) 64).Contains p

def digestAt (slot : HashSlot) (s : State) : Vector UInt8 64 :=
  blockAt s.mem (s.sp + BitVec.ofNat 64 slot.digestOffset) ++
    blockAt s.mem (s.sp + BitVec.ofNat 64 slot.digestOffset + 32#64)

attribute [local irreducible] Crypto.Reference.Ed25519HashRFC.reference
set_option maxHeartbeats 1500000 in
private theorem digestBytes {slot profile base root scope s mid}
    {input : HashStageInput slot profile base root scope s} (result : HashStageResult input mid) :
    digestAt slot mid = (reference input.prefixBytes input.message.bytes).2 := by
  unfold digestAt
  rw [result.sp]
  apply Vector.ext
  intro i fits
  by_cases left : i < 32
  · rw [Vector.getElem_append_left left]
    simpa only [blockAt, Vector.getElem_ofFn, UInt8.ofBitVec_toBitVec] using congrArg UInt8.ofBitVec (result.digest ⟨i, fits⟩)
  · rw [Vector.getElem_append_right fits (by omega : 32 ≤ i)]
    unfold blockAt
    rw [Vector.getElem_ofFn, BitVec.add_assoc, ← show BitVec.ofNat 64 32 = 32#64 from rfl,
      ← BitVec.ofNat_add, show 32 + (i - 32) = i by omega]
    simpa only [blockAt, Vector.getElem_ofFn, UInt8.ofBitVec_toBitVec] using congrArg UInt8.ofBitVec (result.digest ⟨i, fits⟩)

private theorem hashCursor {slot profile base scope initial s mid}
    (c : RootInput profile base scope initial)
    (q : RootCursor base scope initial s (stageStart (HashSlot.stage slot)))
    {env : BorrowEnvironment scope (fun _ => True)} {tick events fpcr}
    (path : Schedule env tick ⟨s, fpcr⟩ events ⟨mid, fpcr⟩)
    {input : HashStageInput slot profile base initial.sp scope s}
    (result : HashStageResult input mid) :
    RootCursor base scope initial mid (stageStart (reduceSlot slot).stage) ∧ NativeABIFields s mid ∧
      (∀ p, scope.protected p → ¬hashWrites slot initial.sp p → mid.mem.cells p = s.mem.cells p) := by
  have pc : mid.pc = base + BitVec.ofNat 64 (stageStart (reduceSlot slot).stage) := by
    cases slot <;> exact result.pc
  have saved := SavedArgs.from_sample (by cases slot <;> decide : slot.stage ≠ .expand) q.args result.saved
  have fields : NativeABIFields (childEntry slot.stage s) mid :=
    ⟨result.x18, result.vectors, result.fpsr, result.thread⟩
  have frame (p : Word) (owned : scope.protected p) (outside : ¬hashWrites slot initial.sp p) :
      mid.mem.cells p = s.mem.cells p := by
    have work := (hash_frame slot base initial.sp s (childEntry slot.stage s) q.pc q.sp rfl).1
    refine result.held p owned (fun h => outside (.inl (work ▸ h))) ?_
    exact fun h => outside (.inr (stackSlot q.sp slot.digestOffset 64 ▸ h))
  refine ⟨q.advance c pc result.live result.sp saved
    (path.keepsStack initial.sp (fun p h => .inr (c.owned.stack p h)) q.stack) ?_,
    platformCompose (dispatchPlatform slot.stage s) fields, frame⟩
  intro p owned outside
  apply frame p owned
  intro hit
  rcases hit with scratch | digest
  · exact outside (workContains q.stack.space 128 1088 (by decide) scratch)
  · exact outside (workContains q.stack.space (1216 + slot.digestOffset) 64
      (by cases slot <;> decide) digest)

private theorem reduceCursor {slot profile base scope initial mid out}
    (c : RootInput profile base scope initial)
    (q : RootCursor base scope initial mid (stageStart (reduceSlot slot).stage))
    {env : BorrowEnvironment scope (fun _ => True)} {tick events fpcr}
    (path : Schedule env tick ⟨mid, fpcr⟩ events ⟨out, fpcr⟩)
    {a : Crypto.Ed25519.ScalarReduce.ARM64.Invocation (Reduce.childBase base)}
    (view : CPUProjection a.cpu = CPUProjection (childEntry (reduceSlot slot).stage mid))
    (result : Crypto.Ed25519.ScalarReduce.ARM64.Result a out)
    (pc : out.pc = base + BitVec.ofNat 64 (stageSite (reduceSlot slot).stage + 4))
    (frame : ∀ p, scope.protected p → ¬Reduce.writes (reduceSlot slot) initial.sp p →
      out.mem.cells p = mid.mem.cells p) :
    RootCursor base scope initial out (afterReduction slot) ∧ out.sp = mid.sp ∧ NativeABIFields mid out := by
  have stack := result.abi.stack.trans (Reduce.setup (reduceSlot slot) base mid a.cpu q.pc view).2.1
  have saved := SavedArgs.through (by cases slot <;> decide : (reduceSlot slot).stage ≠ .expand)
    q.args view result.abi
  have pc' : out.pc = base + BitVec.ofNat 64 (afterReduction slot) := by cases slot <;> exact pc
  refine ⟨q.advance c pc' result.live stack saved
    (path.keepsStack initial.sp (fun p h => .inr (c.owned.stack p h)) q.stack) ?_,
    stack, platformThrough view result.abi⟩
  intro p owned outside
  apply frame p owned
  intro hit
  rcases hit with scratch | reduced
  · exact outside (workContains q.stack.space 992 224 (by decide) scratch)
  · exact outside (workContains q.stack.space (1216 + (reduceSlot slot).destination) 32
      (by cases slot <;> decide) reduced)

def hashReductionWrites (slot : HashSlot) (root p : Word) : Prop :=
  hashWrites slot root p ∨ Reduce.writes (reduceSlot slot) root p

structure HashReductionResult {base : Word} {scope : BorrowScope} {initial s out : State}
    (slot : HashSlot) (pfx message : ByteArray) : Prop where
  cursor : RootCursor base scope initial out (afterReduction slot)
  stack : out.sp = s.sp
  platform : NativeABIFields s out
  value : blockAt out.mem (out.sp + BitVec.ofNat 64 (reduceSlot slot).destination) =
    Crypto.Ed25519.ScalarReduce.reference ((reference pfx message).2)
  frame : ∀ p, scope.protected p → ¬hashReductionWrites slot initial.sp p →
    out.mem.cells p = s.mem.cells p

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem hash_reduce_pair {slot profile base scopeL scopeR initialL initialR s t}
    (left : RootInput profile base scopeL initialL) (right : RootInput profile base scopeR initialR)
    (qL : RootCursor base scopeL initialL s (stageStart (HashSlot.stage slot)))
    (qR : RootCursor base scopeR initialR t (stageStart (HashSlot.stage slot)))
    (stack : s.sp = t.sp) (messagePointer : initialL.readReg64 .x1 = initialR.readReg64 .x1)
    (offset : left.message.offset = right.message.offset)
    (count : left.message.bytes.size = right.message.bytes.size)
    (prefixL prefixR : ByteArray) (widthL : prefixL.size = 8 * slot.words)
    (widthR : prefixR.size = 8 * slot.words)
    (prefixAtL : ∀ i : Fin prefixL.size,
      s.mem.read8 (s.sp + BitVec.ofNat 64 slot.prefixOffset + BitVec.ofNat 64 i.val) = prefixL[i.val]!.toBitVec)
    (prefixAtR : ∀ i : Fin prefixR.size,
      t.mem.read8 (t.sp + BitVec.ofNat 64 slot.prefixOffset + BitVec.ofNat 64 i.val) = prefixR[i.val]!.toBitVec)
    (envL : BorrowEnvironment scopeL (fun _ => True)) (envR : BorrowEnvironment scopeR (fun _ => True))
    (tick : Nat) :
    ∃ outL outR events,
      (∀ fpcr, Schedule envL tick ⟨s, fpcr⟩ events ⟨outL, fpcr⟩) ∧
      (∀ fpcr, Schedule envR tick ⟨t, fpcr⟩ events ⟨outR, fpcr⟩) ∧
      events.length ≤ (stageSetup slot.stage).length + 1 + (18000 * left.message.bytes.size + 1221171) + 756 ∧
      HashReductionResult (base := base) (scope := scopeL) (initial := initialL) (s := s) (out := outL)
        slot prefixL left.message.bytes ∧
      HashReductionResult (base := base) (scope := scopeR) (initial := initialR) (s := t) (out := outR)
        slot prefixR right.message.bytes := by
  let hL := RootCursor.hashInput left qL prefixL widthL prefixAtL
  let hR := RootCursor.hashInput right qR prefixR widthR prefixAtR
  have ptr := qL.args.message.trans (messagePointer.trans qR.args.message.symm)
  obtain ⟨midL, midR, hashing, pathHL, pathHR, bound, hashL, hashR⟩ :=
    hash_stage_scheduled_pair hL hR stack ptr offset count envL envR tick
  obtain ⟨rL, platformHL, frameHL⟩ := hashCursor left qL (pathHL 0) hashL
  obtain ⟨rR, platformHR, frameHR⟩ := hashCursor right qR (pathHR 0) hashR
  obtain ⟨outL, outR, reducing, aL, aR, pathRL, pathRR, length, srcL, srcR, dstL, dstR,
    pcL, pcR, valL, valR, frameRL, frameRR, viewL, viewR⟩ :=
    Reduce.stage_pair (RootCursor.reduceInput left rL) (RootCursor.reduceInput right rR)
      (hashL.sp.trans (stack.trans hashR.sp.symm)) envL envR (tick + hashing.length)
  obtain ⟨endL, spL, platformRL⟩ := reduceCursor left rL (pathRL 0) viewL valL pcL frameRL
  obtain ⟨endR, spR, platformRR⟩ := reduceCursor right rR (pathRR 0) viewR valR pcR frameRR
  have source : (reduceSlot slot).source = slot.digestOffset := by cases slot <;> rfl
  have digestL := digestBytes hashL
  have digestR := digestBytes hashR
  have valueL := valL.bytes
  have valueR := valR.bytes
  rw [source, ← digestAt, digestL] at srcL
  rw [source, ← digestAt, digestR] at srcR
  rw [dstL, srcL] at valueL
  rw [dstR, srcR] at valueR
  refine ⟨outL, outR, hashing ++ reducing, fun fpcr => (pathHL fpcr).append (pathRL fpcr),
    fun fpcr => (pathHR fpcr).append (pathRR fpcr), ?_,
    ⟨endL, spL.trans hashL.sp, platformCompose platformHL platformRL, ?_, ?_⟩,
    ⟨endR, spR.trans hashR.sp, platformCompose platformHR platformRR, ?_, ?_⟩⟩
  · rw [List.length_append, length]
    exact Nat.add_le_add_right bound _
  · rw [spL]
    exact valueL
  · exact fun p owned outside => (frameRL p owned (fun h => outside (.inr h))).trans
      (frameHL p owned (fun h => outside (.inl h)))
  · rw [spR]
    exact valueR
  · exact fun p owned outside => (frameRR p owned (fun h => outside (.inr h))).trans
      (frameHR p owned (fun h => outside (.inl h)))

#print axioms hash_reduce_pair

end Crypto.Ed25519.Sign.ARM64
