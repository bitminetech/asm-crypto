import Proofs.Ed25519Sign.ARM64PointEncodeNative
import Proofs.SHA512OneShot.PermissionView

namespace Crypto.Ed25519.Sign.ARM64.Encode

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Reference.SHA512Block (Word)
open Crypto.HMACSHA256 (regionSlice stackRegion_valid regionSlice_valid regionSlice_inside)
open Crypto.Ed25519.PointEncode.ARM64 (Invocation SamePublic ReferenceResult instructionBound
  encoderRegion powerRegion multiplyRegion freezeRegion exponentRegion inputRegion outputRegion stackRegion
  pointAt readFootprint borrow)
open Crypto.Ed25519.FePow.ARM64 (field_eq_of_cells)
open Crypto.Ed25519

structure Footprint (scope : BorrowScope) (base root : Word) : Prop where
  stack : ∀ p, (localFrame root).Contains p → scope.exclusive p
  images : ∀ p, imageBytes base p → scope.protected p

private theorem codeTransport {prog : Program} {region : Region} {a b : Arm64.Memory}
    (eq : prog.base = region.base ∧ prog.code.length = region.bytes) (valid : region.Valid)
    (before : prog.CodeLoaded a) (same : ∀ p, region.Contains p → b.cells p = a.cells p) : prog.CodeLoaded b := by
  apply codeLoaded_of_cells before
  intro i fits
  rw [eq.1]
  exact same _ (caller_region_contains_offset region valid i (eq.2 ▸ fits))

set_option maxRecDepth 12000 in
theorem ChildImages.transfer {base root a b} (m : ChildImages base root a)
    (cells : ∀ p, imageBytes base p → b.cells p = a.cells p) : ChildImages base root b := by
  refine ⟨?_, ?_, ?_, ?_, m.encoderFits, m.powerFits, m.multiplyFits, m.freezeFits,
    m.exponentFits, ?_, ?_, m.separate⟩
  · exact codeTransport ⟨rfl, rfl⟩ m.encoderFits m.encoder (fun p h => cells p (.inl h))
  · exact codeTransport ⟨rfl, rfl⟩ m.powerFits m.power (fun p h => cells p (.inr (.inl h)))
  · exact codeTransport ⟨rfl, rfl⟩ m.multiplyFits m.multiply (fun p h => cells p (.inr (.inr (.inl h))))
  · exact codeTransport ⟨rfl, rfl⟩ m.freezeFits m.freeze (fun p h => cells p (.inr (.inr (.inr (.inl h)))))
  · refine (field_eq_of_cells _ _ _ (fun i => cells _ (.inr (.inr (.inr (.inr ?_)))))).trans m.literal
    exact caller_region_contains_offset _ m.exponentFits i.val i.isLt
  · intro p h
    exact (Crypto.SHA512OneShot.read_one_of_cell (cells p (.inr (.inr (.inr (.inr h)))))).trans (m.literalRead p h)

structure Input (slot : Slot) (base root : Word) (scope : BorrowScope) (s : State) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (stageStart slot.stage)
  live : s.status = .Running
  sp : s.sp = root - 576#64
  code : (program base).CodeLoaded s.mem
  codeOwned : ∀ i < 300, scope.protected (base + BitVec.ofNat 64 i)
  align : base.toNat % 8 = 0
  stack : HashStack root s.mem
  images : ChildImages base root s.mem
  formed : PointEncode.WellFormed (PointAdd.ARM64.pointAt s (s.sp + 352#64))
  footprint : Footprint scope base root
  rootOutsideFrame : ∀ p, (⟨base, 300⟩ : Region).Contains p → ¬(localFrame root).Contains p
  rootOutsideImages : ∀ p, (⟨base, 300⟩ : Region).Contains p → ¬imageBytes base p

private theorem readWithin {slot base root scope s entry}
    (q : Input slot base root scope s)
    (projection : CPUProjection entry = CPUProjection (childEntry slot.stage s)) :
    ∀ p, (inputRegion entry).Contains p → (localFrame root).Contains p := by
  have geometry := (regions slot base root s entry q.pc q.sp projection).2.1
  have frame := stackRegion_valid root 1792 q.stack.space
  exact fun p hit => regionSlice_inside _ _ _ frame (by decide : 1216 + 352 + 128 ≤ 1792) p (geometry ▸ hit)

private theorem point_kept {slot base root scope s entry}
    (q : Input slot base root scope s)
    (projection : CPUProjection entry = CPUProjection (childEntry slot.stage s))
    (cells : SameCellsOn scope.protected s.mem entry.mem) :
    pointAt entry = PointAdd.ARM64.pointAt s (s.sp + 352#64) := by
  have address := (setup slot base s entry q.pc projection).2.2.2.1
  have frame := stackRegion_valid root 1792 q.stack.space
  have geometry := (regions slot base root s entry q.pc q.sp projection).2.1
  have fits : (inputRegion entry).Valid := geometry.symm ▸ regionSlice_valid _ _ _ frame
    (by decide : 1216 + 352 + 128 ≤ 1792)
  apply Vector.ext
  intro i hi
  have held := q.footprint.stack _ (readWithin q projection _ (caller_region_contains_offset _ fits i hi))
  have read := read8_of_cell _ (cells _ (.inr held)).symm
  rw [show (inputRegion entry).base = s.sp + 352#64 from address] at read
  simp only [pointAt, PointAdd.ARM64.pointAt, Vector.getElem_ofFn, inputRegion, address, read]

private def argument {slot base root scope s} (q : Input slot base root scope s)
    (entry : State) (projection : CPUProjection entry = CPUProjection (childEntry slot.stage s))
    (cells : SameCellsOn scope.protected s.mem entry.mem) : Invocation (childBase base) :=
  admit slot base root s entry q.pc q.sp q.live q.align projection
    (q.stack.transfer (fun p hit => (cells p (.inr (q.footprint.stack p hit))).symm))
    (q.images.transfer (fun p hit => (cells p (q.footprint.images p hit)).symm))
    (point_kept q projection cells ▸ q.formed)

set_option maxRecDepth 12000 in
private theorem argumentScope {slot base root scope s} (q : Input slot base root scope s)
    (entry : State) (projection : CPUProjection entry = CPUProjection (childEntry slot.stage s))
    (cells : SameCellsOn scope.protected s.mem entry.mem) :
    Ownership (childBase base) (argument q entry projection cells).cpu scope ∧
      ¬(borrow (childBase base) entry).protected (entry.readReg64 .lr) := by
  have geometry := regions slot base root s entry q.pc q.sp projection
  have frame := stackRegion_valid root 1792 q.stack.space
  have inFrame : ∀ p, (borrow (childBase base) entry).exclusive p → (localFrame root).Contains p := by
    intro p hit
    rcases hit with stack | output
    · exact regionSlice_inside _ _ _ frame (by decide : 768 + 448 ≤ 1792) p (geometry.1 ▸ stack)
    · exact regionSlice_inside _ _ _ frame
        (by change 1216 + slot.output + 32 ≤ 1792; cases slot <;> decide) p (geometry.2.2 ▸ output)
  have classify (p : Word) (h : (borrow (childBase base) entry).protected p) :
      imageBytes base p ∨ (localFrame root).Contains p := by
    rcases h with (wrapper | power | mul | freeze | literal | input) | own
    · exact .inl (.inl wrapper)
    · exact .inl (.inr (.inl power))
    · exact .inl (.inr (.inr (.inl mul)))
    · exact .inl (.inr (.inr (.inr (.inl freeze))))
    · exact .inl (.inr (.inr (.inr (.inr literal))))
    · exact .inr (readWithin q projection p input)
    · exact .inr (inFrame p own)
  refine ⟨⟨fun p h => (classify p h).elim (q.footprint.images p) (fun h => .inr (q.footprint.stack p h)),
    fun p h => q.footprint.stack p (inFrame p h)⟩, ?_⟩
  intro hit
  have rootTextValid : (⟨base, 300⟩ : Region).Valid := (codeLoaded_iff.mp q.code).2.1
  have link := (setup slot base s entry q.pc projection).2.2.2.2.2
  have inRoot : (⟨base, 300⟩ : Region).Contains (entry.readReg64 .lr) := by
    rw [link]
    exact caller_region_contains_offset _ rootTextValid _ (by change _ < 300; cases slot <;> decide)
  exact (classify _ hit).elim (q.rootOutsideImages _ inRoot) (q.rootOutsideFrame _ inRoot)

def writes (slot : Slot) (root : Word) (p : Word) : Prop :=
  (Crypto.HMACSHA256.regionSlice (localFrame root) 768 448).Contains p ∨
  (Crypto.HMACSHA256.regionSlice (localFrame root) (1216 + slot.output) 32).Contains p

private theorem writesOfChild {slot base root scope s entry} (q : Input slot base root scope s)
    (view : CPUProjection entry = CPUProjection (childEntry slot.stage s))
    (p : Word) (hit : (borrow (childBase base) entry).exclusive p) : writes slot root p := by
  have geometry := regions slot base root s entry q.pc q.sp view
  rcases hit with stack | output
  · exact .inl (geometry.1 ▸ stack)
  · exact .inr (geometry.2.2 ▸ output)

set_option maxHeartbeats 2000000 in
theorem stage_pair {slot base rootL rootR scopeL scopeR s t}
    (left : Input slot base rootL scopeL s) (right : Input slot base rootR scopeR t)
    (sameStack : s.sp = t.sp)
    (envL : BorrowEnvironment scopeL (fun _ => True)) (envR : BorrowEnvironment scopeR (fun _ => True))
    (tick : Nat) :
    ∃ outL outR events, ∃ a b : Invocation (childBase base),
      (∀ fpcr, Schedule envL tick ⟨s, fpcr⟩ events ⟨outL, fpcr⟩) ∧
      (∀ fpcr, Schedule envR tick ⟨t, fpcr⟩ events ⟨outR, fpcr⟩) ∧
      events.length ≤ instructionBound + 3 ∧
      pointAt a.cpu = PointAdd.ARM64.pointAt s (s.sp + 352#64) ∧
      pointAt b.cpu = PointAdd.ARM64.pointAt t (t.sp + 352#64) ∧
      (outputRegion a.cpu).base = s.sp + BitVec.ofNat 64 slot.output ∧
      (outputRegion b.cpu).base = t.sp + BitVec.ofNat 64 slot.output ∧
      outL.pc = base + BitVec.ofNat 64 (stageSite slot.stage + 4) ∧
      outR.pc = base + BitVec.ofNat 64 (stageSite slot.stage + 4) ∧
      ReferenceResult a outL ∧ ReferenceResult b outR ∧
      (∀ p, scopeL.protected p → ¬writes slot rootL p → outL.mem.cells p = s.mem.cells p) ∧
      (∀ p, scopeR.protected p → ¬writes slot rootR p → outR.mem.cells p = t.mem.cells p) ∧
      CPUProjection a.cpu = CPUProjection (childEntry slot.stage s) ∧
      CPUProjection b.cpu = CPUProjection (childEntry slot.stage t) := by
  obtain ⟨entryL, frontL, runL, count, viewL, heldL, accessL, traceL⟩ :=
    dispatch_scheduled slot.stage left.pc left.live left.code left.codeOwned envL tick
  obtain ⟨entryR, frontR, runR, _, viewR, heldR, accessR, traceR⟩ :=
    dispatch_scheduled slot.stage right.pc right.live right.code right.codeOwned envR tick
  have same : frontL = frontR := by rw [traceL, traceR, sameStack]
  let a := argument left entryL viewL heldL
  let b := argument right entryR viewR heldR
  obtain ⟨_, spL, _, inputL, outputL, linkL⟩ := setup slot base s entryL left.pc viewL
  obtain ⟨_, spR, _, inputR, outputR, linkR⟩ := setup slot base t entryR right.pc viewR
  have sp := sameStack
  have pub : SamePublic a b := by
    refine ⟨spL.trans (sp.trans spR.symm), ?_, ?_, linkL.trans linkR.symm⟩
    · change entryL.readReg64 .x0 = entryR.readReg64 .x0
      rw [inputL, inputR, sp]
    · change entryL.readReg64 .x1 = entryR.readReg64 .x1
      rw [outputL, outputR, sp]
  obtain ⟨ownedL, stopL⟩ := argumentScope left entryL viewL heldL
  obtain ⟨ownedR, stopR⟩ := argumentScope right entryR viewR heldR
  obtain ⟨outL, outR, tail, childL, childR, steps, valueL, valueR, frameL, frameR⟩ :=
    scheduled_pair pub stopL stopR ownedL ownedR envL envR (tick + frontL.length)
  refine ⟨outL, outR, frontL ++ tail, a, b, ?_, ?_, ?_, point_kept left viewL heldL,
    point_kept right viewR heldR, outputL, outputR, valueL.returns.trans linkL, valueR.returns.trans linkR,
    valueL, valueR, ?_, ?_, viewL, viewR⟩
  · intro fpcr
    exact (Schedule.ofLocal runL accessL fpcr).append (childL fpcr)
  · intro fpcr
    rw [same]
    exact (Schedule.ofLocal runR accessR fpcr).append (by simpa only [← same] using childR fpcr)
  · rw [List.length_append, count]
    cases slot <;> change 3 + tail.length ≤ instructionBound + 3 <;> omega
  · exact fun p owned outside => (frameL p owned (fun hit => outside (writesOfChild left viewL p hit))).trans (heldL p owned).symm
  · exact fun p owned outside => (frameR p owned (fun hit => outside (writesOfChild right viewR p hit))).trans (heldR p owned).symm

#print axioms stage_pair

end Crypto.Ed25519.Sign.ARM64.Encode
