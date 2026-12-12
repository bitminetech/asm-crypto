import Proofs.Ed25519Sign.ARM64Expand
import Proofs.Ed25519Sign.ARM64Schedule
import Proofs.Ed25519Sign.ARM64ExpandPlatform
import Proofs.Ed25519Sign.ARM64SavedArgs

namespace Crypto.Ed25519.Sign.ARM64.Expander

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Ed25519.Expand.ARM64 (Invocation NativeResult LinkProfile specification expand_matched shaBase)
open Crypto.SHA512Final.ARM64 (FramedSchedule)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay)
open Crypto.Reference.SHA512Block (Word)
open Crypto.Poly1305.ARM64 (NativeABIFields)
open Crypto.Ed25519.PointEncode.ARM64 (platformCompose)

set_option maxHeartbeats 2400000 in
theorem scheduled_pair {profile : LinkProfile} {base : Word} (left right : Invocation base profile)
    (pub : Invocation.PubliclyAgrees left right)
    (padL : PaddingBytes (shaBase profile base) left.cpu.mem)
    (padR : PaddingBytes (shaBase profile base) right.cpu.mem)
    {scopeL scopeR : BorrowScope}
    (insideL : ∀ p, left.memory.scope.protected p → scopeL.protected p)
    (insideR : ∀ p, right.memory.scope.protected p → scopeR.protected p)
    (exclusiveL : ∀ p, left.memory.scope.exclusive p → scopeL.exclusive p)
    (exclusiveR : ∀ p, right.memory.scope.exclusive p → scopeR.exclusive p)
    (envL : BorrowEnvironment scopeL (fun _ => True))
    (envR : BorrowEnvironment scopeR (fun _ => True)) (tick : Nat) :
    ∃ outL outR events,
      (∀ fpcr, Schedule envL tick ⟨left.cpu, fpcr⟩ events ⟨outL, fpcr⟩) ∧
      (∀ fpcr, Schedule envR tick ⟨right.cpu, fpcr⟩ events ⟨outR, fpcr⟩) ∧
      events.length ≤ 35393 ∧ NativeResult left outL ∧ NativeResult right outR ∧
      (∀ p, scopeL.protected p → ¬left.memory.scope.exclusive p → outL.mem.cells p = left.cpu.mem.cells p) ∧
      (∀ p, scopeR.protected p → ¬right.memory.scope.exclusive p → outR.mem.cells p = right.cpu.mem.cells p) ∧
      NativeABIFields left.cpu outL ∧ NativeABIFields right.cpu outR := by
  obtain ⟨events, _, _, traceL, traceR, resultsL, resultsR, count⟩ :=
    expand_matched left.matchedEntry right.matchedEntry pub.stack pub.input pub.output pub.link
  obtain ⟨outL, runL, valueL, platformL⟩ := lift_native_platform left (childEnvironment insideL exclusiveL envL tick) padL traceL resultsL
  obtain ⟨outR, runR, valueR, platformR⟩ := lift_native_platform right (childEnvironment insideR exclusiveR envR tick) padR traceR resultsR
  have leftFramed (fpcr : BitVec 32) : FramedSchedule envL tick ⟨left.cpu, fpcr⟩ events ⟨outL, fpcr⟩ := by
    simpa only [Nat.add_zero] using liftSchedule insideL exclusiveL envL tick (runL fpcr)
  have rightFramed (fpcr : BitVec 32) : FramedSchedule envR tick ⟨right.cpu, fpcr⟩ events ⟨outR, fpcr⟩ := by
    simpa only [Nat.add_zero] using liftSchedule insideR exclusiveR envR tick (runR fpcr)
  refine ⟨outL, outR, events, fun fpcr => Schedule.ofChild (leftFramed fpcr) fun e seen =>
      liftCallAccess insideL exclusiveL (traceL.borrowed_accesses (left.memory.scoped left.layout left.cpu.mem) e seen),
    fun fpcr => Schedule.ofChild (rightFramed fpcr) fun e seen =>
      liftCallAccess insideR exclusiveR (traceR.borrowed_accesses (right.memory.scoped right.layout right.cpu.mem) e seen), count, valueL, valueR, ?_, ?_, platformL, platformR⟩
  · intro p held outside
    apply framedPreservesCell (leftFramed 0) valueL.abi.live p held
    intro e seen write
    have allowed := traceL.borrowed_accesses (left.memory.scoped left.layout left.cpu.mem) e seen
    exact outside (allowed.2.1 p write)
  · intro p held outside
    apply framedPreservesCell (rightFramed 0) valueR.abi.live p held
    intro e seen write
    have allowed := traceR.borrowed_accesses (right.memory.scoped right.layout right.cpu.mem) e seen
    exact outside (allowed.2.1 p write)

structure Footprint (scope : BorrowScope) (profile : Crypto.Ed25519.Hash.ARM64.LinkProfile)
    (base root : Word) (before : State) : Prop where
  stack : ∀ p, (localFrame root).Contains p → scope.exclusive p
  seed : ∀ p, (seedRegion before).Contains p → scope.protected p
  text : ∀ p, (expandText base).Contains p → scope.protected p
  sha : ∀ p, (Crypto.Ed25519.Hash.ARM64.shaRegion profile (base + 880#64)).Contains p → scope.protected p

structure Input (profile : Crypto.Ed25519.Hash.ARM64.LinkProfile) (base root : Word)
    (scope : BorrowScope) (s : State) where
  pc : s.pc = base + 32#64
  live : s.status = .Running
  sp : s.sp = root - 576#64
  text : (program base).CodeLoaded s.mem
  textOwned : ∀ offset < 300, scope.protected (base + BitVec.ofNat 64 offset)
  seed : Vector UInt8 32
  seedAt : ∀ i : Fin 32, s.mem.read8 (s.readReg64 .x0 + BitVec.ofNat 64 i.val) = seed[i.val].toBitVec
  resources : Resources profile base root s s
  padding : PaddingBytes (Crypto.Ed25519.Hash.ARM64.shaBase profile (base + 880#64)) s.mem
  footprint : Footprint scope profile base root s

private def argument {profile base root scope s} (caller : Input profile base root scope s)
    (entry : State) (projection : CPUProjection entry = CPUProjection (childEntry .expand s))
    (cells : SameCellsOn scope.protected s.mem entry.mem) : Invocation (base + 720#64) (linkProfile profile) := by
  have resources := caller.resources.transfer
    (fun p hit => (cells p (.inr (caller.footprint.stack p hit))).symm)
    (fun p hit => (cells p (caller.footprint.seed p hit)).symm)
    (fun p hit => (cells p (caller.footprint.text p hit)).symm)
    (fun p hit => (cells p (caller.footprint.sha p hit)).symm)
  apply admit profile base root s entry caller.pc caller.live caller.sp projection resources caller.seed
  intro i
  have inside := caller_region_contains_offset _ caller.resources.geometry.seedValid i.val i.isLt
  exact (read8_of_cell _ (cells _ (caller.footprint.seed _ inside)).symm).trans (caller.seedAt i)

private theorem argumentScope {profile base root scope s} (caller : Input profile base root scope s)
    (entry : State) (projection : CPUProjection entry = CPUProjection (childEntry .expand s))
    (cells : SameCellsOn scope.protected s.mem entry.mem) :
    let invocation := argument caller entry projection cells
    (∀ p, invocation.memory.scope.protected p → scope.protected p) ∧
    (∀ p, invocation.memory.scope.exclusive p → scope.exclusive p) := by
  let c := argument caller entry projection cells
  have regions := Expander.regions profile base root s entry caller.pc caller.sp projection
  have seedEq : c.memory.seed = seedRegion s := regions.2.2
  have shaEq : c.memory.sha = Crypto.Ed25519.Hash.ARM64.shaRegion profile (base + 880#64) := by
    change (⟨Crypto.Ed25519.Expand.ARM64.shaBase (linkProfile profile) (base + 720#64), 2352⟩ : Region) = _
    rw [sha_address]
    rfl
  have valid := Crypto.HMACSHA256.stackRegion_valid root 1792 caller.resources.geometry.space
  have exclusive : ∀ p, c.memory.scope.exclusive p → scope.exclusive p := by
    intro p hit
    apply caller.footprint.stack
    rcases hit with output | frame
    · exact Crypto.HMACSHA256.regionSlice_inside _ _ _ valid (by decide : 1216 + 64 ≤ 1792) p
        (regions.2.1 ▸ output)
    · exact Crypto.HMACSHA256.regionSlice_inside _ _ _ valid (by decide : 0 + 1216 ≤ 1792) p (regions.1 ▸ frame)
  refine ⟨?_, exclusive⟩
  intro p hit
  rcases hit with (seed | text | sha) | own
  · exact caller.footprint.seed p (seedEq ▸ seed)
  · exact caller.footprint.text p text
  · exact caller.footprint.sha p (shaEq ▸ sha)
  · exact .inr (exclusive p own)

private theorem callLR {s entry : State} {base : Word}
    (pc : s.pc = base + 32#64)
    (projection : CPUProjection entry = CPUProjection (childEntry .expand s)) :
    entry.readReg64 .lr = base + 56#64 := by
  let prepared := runDecoded (stageSetup .expand) s
  have branch := Crypto.Ed25519.PublicKey.ARM64.linkedBranch_effect prepared (callDelta .expand)
  have reg := congrArg (fun t : State => t.readReg64 .lr) projection
  simp only [projection_read64] at reg
  rw [reg]
  change (Crypto.Ed25519.PublicKey.ARM64.linkedBranch prepared (callDelta .expand)).readReg64 .lr = _
  have atBranch : prepared.pc = s.pc + 20#64 := (stage_arguments .expand s).2.2.2
  rw [branch.link, atBranch, pc]
  simp only [BitVec.add_assoc]
  rfl

def writeArea (root : Word) : Region := Crypto.HMACSHA256.regionSlice (localFrame root) 0 1280

private theorem writesInside {profile base root scope s} (q : Input profile base root scope s)
    {entry : State} (projection : CPUProjection entry = CPUProjection (childEntry .expand s))
    (p : Word) (hit : (Crypto.Ed25519.Expand.ARM64.memory (linkProfile profile) (base + 720#64) entry).scope.exclusive p) :
    (writeArea root).Contains p := by
  have areas := regions profile base root s entry q.pc q.sp projection
  rcases hit with output | stack
  · have h : (Crypto.HMACSHA256.regionSlice (localFrame root) 1216 64).Contains p := areas.2.1 ▸ output
    unfold writeArea Crypto.HMACSHA256.regionSlice Region.Contains at h ⊢
    have frame := Crypto.HMACSHA256.stackRegion_valid root 1792 q.resources.geometry.space
    have bound : ((localFrame root).base + 1216#64).toNat = (localFrame root).base.toNat + 1216 := by
      apply BitVec.toNat_add_of_lt
      change (localFrame root).base.toNat + 1216 < 2^64
      have h := frame
      change (localFrame root).base.toNat + 1792 ≤ 2^64 at h
      omega
    change ((localFrame root).base + 1216#64).toNat ≤ p.toNat ∧
      p.toNat < ((localFrame root).base + 1216#64).toNat + 64 at h
    rw [bound] at h
    simp only [BitVec.add_zero]
    omega
  · have h : (Crypto.HMACSHA256.regionSlice (localFrame root) 0 1216).Contains p := areas.1 ▸ stack
    unfold writeArea Crypto.HMACSHA256.regionSlice Region.Contains at h ⊢
    change ((localFrame root).base + 0#64).toNat ≤ p.toNat ∧
      p.toNat < ((localFrame root).base + 0#64).toNat + 1216 at h
    change ((localFrame root).base + 0#64).toNat ≤ p.toNat ∧
      p.toNat < ((localFrame root).base + 0#64).toNat + 1280
    omega

private theorem padActual {profile base root scope} {s entry : State} (q : Input profile base root scope s)
    (cells : SameCellsOn scope.protected s.mem entry.mem) :
    PaddingBytes (shaBase (linkProfile profile) (base + 720#64)) entry.mem := by
  rw [sha_address]
  apply q.padding.transfer
  intro i j
  have off := paddingOffsetFits i
  have hit := caller_region_contains_offset
    (Crypto.Ed25519.Hash.ARM64.shaRegion profile (base + 880#64)) q.resources.geometry.shaValid
    (paddingOffsets[i.val] + j.val) (by change paddingOffsets[i.val] + j.val < 2352; have := j.isLt; omega)
  exact (cells _ (q.footprint.sha _ hit)).symm

set_option maxHeartbeats 3000000 in
theorem stage_pair {profile base rootL rootR scopeL scopeR s t}
    (left : Input profile base rootL scopeL s) (right : Input profile base rootR scopeR t)
    (sameStack : s.sp = t.sp)
    (seedPointer : s.readReg64 .x0 = t.readReg64 .x0)
    (envL : BorrowEnvironment scopeL (fun _ => True)) (envR : BorrowEnvironment scopeR (fun _ => True))
    (tick : Nat) :
    ∃ outL outR events, ∃ a b : Invocation (base + 720#64) (linkProfile profile),
      (∀ fpcr, Schedule envL tick ⟨s, fpcr⟩ events ⟨outL, fpcr⟩) ∧
      (∀ fpcr, Schedule envR tick ⟨t, fpcr⟩ events ⟨outR, fpcr⟩) ∧
      events.length ≤ 35399 ∧
      a.seed = left.seed ∧ b.seed = right.seed ∧
      a.cpu.readReg64 .x1 = s.sp ∧ b.cpu.readReg64 .x1 = t.sp ∧
      outL.pc = base + 56#64 ∧ outR.pc = base + 56#64 ∧
      NativeResult a outL ∧ NativeResult b outR ∧
      (∀ p, scopeL.protected p → ¬(writeArea rootL).Contains p → outL.mem.cells p = s.mem.cells p) ∧
      (∀ p, scopeR.protected p → ¬(writeArea rootR).Contains p → outR.mem.cells p = t.mem.cells p) ∧
      CPUProjection a.cpu = CPUProjection (childEntry .expand s) ∧
      CPUProjection b.cpu = CPUProjection (childEntry .expand t) ∧
      NativeABIFields s outL ∧ NativeABIFields t outR := by
  obtain ⟨entryL, setupL, runL, steps, viewL, cellsL, accessL, traceL⟩ :=
    dispatch_scheduled .expand left.pc left.live left.text left.textOwned envL tick
  obtain ⟨entryR, setupR, runR, _, viewR, cellsR, accessR, traceR⟩ :=
    dispatch_scheduled .expand right.pc right.live right.text right.textOwned envR tick
  have same : setupL = setupR := by rw [traceL, traceR, sameStack]
  let a := argument left entryL viewL cellsL
  let b := argument right entryR viewR cellsR
  have valuesL := setup base s entryL left.pc viewL
  have valuesR := setup base t entryR right.pc viewR
  have agree : Invocation.PubliclyAgrees a b :=
    ⟨valuesL.2.1.trans (sameStack.trans valuesR.2.1.symm),
      valuesL.2.2.2.1.trans (seedPointer.trans valuesR.2.2.2.1.symm),
      valuesL.2.2.2.2.trans (sameStack.trans valuesR.2.2.2.2.symm),
      (callLR left.pc viewL).trans (callLR right.pc viewR).symm⟩
  have inL := argumentScope left entryL viewL cellsL
  have inR := argumentScope right entryR viewR cellsR
  obtain ⟨outL, outR, child, childL, childR, work, valueL, valueR, frameL, frameR, platformL, platformR⟩ :=
    scheduled_pair a b agree (padActual left cellsL) (padActual right cellsR) inL.1 inR.1 inL.2 inR.2 envL envR (tick + setupL.length)
  refine ⟨outL, outR, setupL ++ child, a, b, ?_, ?_, ?_, rfl, rfl, valuesL.2.2.2.2, valuesR.2.2.2.2,
    valueL.abi.returnPC.trans (callLR left.pc viewL), valueR.abi.returnPC.trans (callLR right.pc viewR),
    valueL, valueR, ?_, ?_, viewL, viewR,
    platformCompose (platformCompose (dispatchPlatform .expand s) (platformFromProjection viewL)) platformL,
    platformCompose (platformCompose (dispatchPlatform .expand t) (platformFromProjection viewR)) platformR⟩
  · intro fpcr
    exact (Schedule.ofLocal runL accessL fpcr).append (childL fpcr)
  · intro fpcr
    rw [same]
    exact (Schedule.ofLocal runR accessR fpcr).append (by simpa only [← same] using childR fpcr)
  · rw [List.length_append, steps]
    change 6 + child.length ≤ 35399
    omega
  · exact fun p held outside => (frameL p held (fun hit => outside (writesInside left viewL p hit))).trans (cellsL p held).symm
  · exact fun p held outside => (frameR p held (fun hit => outside (writesInside right viewR p hit))).trans (cellsR p held).symm

#print axioms scheduled_pair
#print axioms stage_pair

end Crypto.Ed25519.Sign.ARM64.Expander
