import Proofs.Ed25519Sign.ARM64Reduce
import Proofs.Ed25519ScalarReduce.ARMClipped
import Proofs.Ed25519Sign.ARM64LinkedStage

namespace Crypto.Ed25519.Sign.ARM64.Reduce

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.Reference.SHA512Block (Word)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid stackRegion_valid)
open Crypto.Ed25519.ScalarReduce.ARM64 (Invocation Text Result SamePublic inputRegion outputRegion localsRegion
  scopeAt wholeEvents whole_events_public whole_event_count blockAt blockAt_same_cells inputAt)

structure Input (slot : Slot) (base root : Word) (scope : BorrowScope) (s : State) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (stageStart slot.stage)
  live : s.status = .Running
  sp : s.sp = root - 576#64
  code : (program base).CodeLoaded s.mem
  codeOwned : ∀ i < 300, scope.protected (base + BitVec.ofNat 64 i)
  align : base.toNat % 8 = 0
  stack : HashStack root s.mem
  images : Images base root s.mem
  owned : Footprint scope base root

private def argument {slot base root scope s} (q : Input slot base root scope s)
    (entry : State) (projection : CPUProjection entry = CPUProjection (childEntry slot.stage s))
    (cells : SameCellsOn scope.protected s.mem entry.mem) : Invocation (childBase base) :=
  admit slot base root s entry q.pc q.sp q.live q.align projection
    (q.stack.transfer (fun p hit => (cells p (.inr (q.owned.frame p hit))).symm))
    (q.images.transfer q.owned cells)

private theorem argumentScope {slot base root scope s} (q : Input slot base root scope s)
    (entry : State) (projection : CPUProjection entry = CPUProjection (childEntry slot.stage s))
    (cells : SameCellsOn scope.protected s.mem entry.mem) :
    let c := argument q entry projection cells
    (∀ p, (scopeAt (childBase base) c.cpu).protected p → scope.protected p) ∧
      (∀ p, (scopeAt (childBase base) c.cpu).exclusive p → scope.exclusive p) := by
  have geometry := regions slot base root s entry q.pc q.sp projection
  have frame := stackRegion_valid root 1792 q.stack.space
  have exclusive : ∀ p, (scopeAt (childBase base) entry).exclusive p → scope.exclusive p := by
    intro p hit
    apply q.owned.frame
    rcases hit with stack | output
    · exact regionSlice_inside _ _ _ frame (by decide : 992 + 224 ≤ 1792) p (geometry.1 ▸ stack)
    · exact regionSlice_inside _ _ _ frame
        (by change 1216 + slot.destination + 32 ≤ 1792; cases slot <;> decide) p (geometry.2.2 ▸ output)
  refine ⟨?_, exclusive⟩
  intro p hit
  rcases hit with (⟨t, text⟩ | pool | ⟨input, _⟩) | own
  · exact q.owned.text t p text
  · exact q.owned.pool p pool
  · exact .inr (q.owned.frame p (regionSlice_inside _ _ _ frame
      (by change 1216 + slot.source + 64 ≤ 1792; cases slot <;> decide) p (geometry.2.1 ▸ input)))
  · exact .inr (exclusive p own)

set_option maxHeartbeats 1200000 in
private theorem sourceBytes {slot base root scope s entry} (q : Input slot base root scope s)
    (projection : CPUProjection entry = CPUProjection (childEntry slot.stage s))
    (cells : SameCellsOn scope.protected s.mem entry.mem) :
    inputAt entry = blockAt s.mem (s.sp + BitVec.ofNat 64 slot.source) ++
      blockAt s.mem (s.sp + BitVec.ofNat 64 slot.source + 32#64) := by
  have address := (setup slot base s entry q.pc projection).2.2.2.1
  have inFrame := regionSlice_inside _ _ _ (stackRegion_valid root 1792 q.stack.space)
    (by change 1216 + slot.source + 64 ≤ 1792; cases slot <;> decide)
  have localSlot := (regions slot base root s entry q.pc q.sp projection).2.1
  have inputValid : (inputRegion entry).Valid := localSlot.symm ▸
    regionSlice_valid _ _ _ (stackRegion_valid root 1792 q.stack.space)
      (by change 1216 + slot.source + 64 ≤ 1792; cases slot <;> decide)
  have read (idx : Nat) (within : idx < 64) :
      entry.mem.cells (entry.readReg64 .x0 + BitVec.ofNat 64 idx) =
        s.mem.cells (entry.readReg64 .x0 + BitVec.ofNat 64 idx) :=
    by
      have hit := caller_region_contains_offset (inputRegion entry) inputValid idx within
      change (inputRegion entry).Contains (entry.readReg64 .x0 + BitVec.ofNat 64 idx) at hit
      exact (cells _ (.inr (q.owned.frame _ (inFrame _ (localSlot ▸ hit))))).symm
  unfold inputAt
  rw [← address]
  have first : blockAt entry.mem (entry.readReg64 .x0) = blockAt s.mem (entry.readReg64 .x0) := by
    apply blockAt_same_cells
    intro i
    exact read i.val (by have := i.isLt; omega)
  have last : blockAt entry.mem (entry.readReg64 .x0 + 32#64) =
      blockAt s.mem (entry.readReg64 .x0 + 32#64) := by
    apply blockAt_same_cells
    intro i
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 32 = 32#64 from rfl, ← BitVec.ofNat_add]
    exact read (32 + i.val) (by have := i.isLt; omega)
  change blockAt entry.mem (entry.readReg64 .x0) ++ blockAt entry.mem (entry.readReg64 .x0 + 32#64) =
    blockAt s.mem (entry.readReg64 .x0) ++ blockAt s.mem (entry.readReg64 .x0 + 32#64)
  rw [first, last]

private theorem native {base : Word} (call : Invocation base)
    {scope : BorrowScope} (inside : ∀ p, (scopeAt base call.cpu).protected p → scope.protected p)
    (exclusive : ∀ p, (scopeAt base call.cpu).exclusive p → scope.exclusive p)
    (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat) :
    ∃ out, LinkedSchedule (Text.program base) env tick call.cpu (wholeEvents call.cpu) out ∧
      Result call out ∧ (∀ p, scope.protected p → ¬(scopeAt base call.cpu).exclusive p → out.mem.cells p = call.cpu.mem.cells p) ∧
      (∀ e ∈ wholeEvents call.cpu, CallAccess scope (observedAccessEvent e)) := by
  obtain ⟨out, run, value, access⟩ := call.scheduled_ambient (childEnvironment inside exclusive env tick)
  have lifted : LinkedSchedule (Text.program base) env tick call.cpu (wholeEvents call.cpu) out := by
    simpa only [Nat.add_zero] using liftLinked inside exclusive env tick run
  exact ⟨out, lifted, value, fun p held outside =>
    linkedKeepsCell lifted _ (fun e hit a => (access e hit).2.1 a) p held outside,
    fun e hit => liftCallAccess inside exclusive (access e hit)⟩

def writes (slot : Slot) (root : Word) (p : Word) : Prop :=
  (regionSlice (localFrame root) 992 224).Contains p ∨
  (regionSlice (localFrame root) (1216 + slot.destination) 32).Contains p

private theorem writesOfChild {slot base root scope s entry} (q : Input slot base root scope s)
    (view : CPUProjection entry = CPUProjection (childEntry slot.stage s))
    (p : Word) (hit : (scopeAt (childBase base) entry).exclusive p) : writes slot root p := by
  have geometry := regions slot base root s entry q.pc q.sp view
  rcases hit with stack | output
  · exact .inl (geometry.1 ▸ stack)
  · exact .inr (geometry.2.2 ▸ output)

set_option maxHeartbeats 2400000 in
theorem stage_pair {slot base rootL rootR scopeL scopeR s t}
    (left : Input slot base rootL scopeL s) (right : Input slot base rootR scopeR t)
    (sameStack : s.sp = t.sp)
    (envL : BorrowEnvironment scopeL (fun _ => True)) (envR : BorrowEnvironment scopeR (fun _ => True))
    (tick : Nat) :
    ∃ outL outR events, ∃ a b : Invocation (childBase base),
      (∀ fpcr, Schedule envL tick ⟨s, fpcr⟩ events ⟨outL, fpcr⟩) ∧
      (∀ fpcr, Schedule envR tick ⟨t, fpcr⟩ events ⟨outR, fpcr⟩) ∧ events.length = 756 ∧
      inputAt a.cpu = blockAt s.mem (s.sp + BitVec.ofNat 64 slot.source) ++
        blockAt s.mem (s.sp + BitVec.ofNat 64 slot.source + 32#64) ∧
      inputAt b.cpu = blockAt t.mem (t.sp + BitVec.ofNat 64 slot.source) ++
        blockAt t.mem (t.sp + BitVec.ofNat 64 slot.source + 32#64) ∧
      (outputRegion a.cpu).base = s.sp + BitVec.ofNat 64 slot.destination ∧
      (outputRegion b.cpu).base = t.sp + BitVec.ofNat 64 slot.destination ∧
      outL.pc = base + BitVec.ofNat 64 (stageSite slot.stage + 4) ∧
      outR.pc = base + BitVec.ofNat 64 (stageSite slot.stage + 4) ∧
      Result a outL ∧ Result b outR ∧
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
  have pub : SamePublic a.cpu b.cpu := by
    refine ⟨?_, ?_, spL.trans (sp.trans spR.symm), linkL.trans linkR.symm⟩
    · change entryL.readReg64 .x0 = entryR.readReg64 .x0
      rw [inputL, inputR, sp]
    · change entryL.readReg64 .x1 = entryR.readReg64 .x1
      rw [outputL, outputR, sp]
  obtain ⟨insideL, ownL⟩ := argumentScope left entryL viewL heldL
  obtain ⟨insideR, ownR⟩ := argumentScope right entryR viewR heldR
  obtain ⟨outL, childL, valueL, frameL, childAccessL⟩ := native a insideL ownL envL (tick + frontL.length)
  obtain ⟨outR, childR, valueR, frameR, childAccessR⟩ := native b insideR ownR envR (tick + frontR.length)
  rw [← whole_events_public a b pub] at childR childAccessR
  refine ⟨outL, outR, frontL ++ wholeEvents a.cpu, a, b, ?_, ?_, ?_,
    sourceBytes left viewL heldL, sourceBytes right viewR heldR, outputL, outputR,
    valueL.pc.trans linkL, valueR.pc.trans linkR, valueL, valueR, ?_, ?_, viewL, viewR⟩
  · intro fpcr
    exact (Schedule.ofLocal runL accessL fpcr).append (Schedule.ofLocal childL childAccessL fpcr)
  · intro fpcr
    rw [same]
    exact (Schedule.ofLocal runR accessR fpcr).append (Schedule.ofLocal childR childAccessR fpcr)
  · rw [List.length_append, count, whole_event_count]
    cases slot <;> decide
  · exact fun p owned outside => (frameL p owned (fun hit => outside (writesOfChild left viewL p hit))).trans (heldL p owned).symm
  · exact fun p owned outside => (frameR p owned (fun hit => outside (writesOfChild right viewR p hit))).trans (heldR p owned).symm

#print axioms stage_pair

end Crypto.Ed25519.Sign.ARM64.Reduce
