import Proofs.Ed25519PointDecode.ARM64ObservationFlow
import Proofs.Ed25519PointDecode.ARM64FieldTests
import Proofs.Ed25519PointDecode.RISCV64RootFinish

namespace Crypto.Ed25519.PointDecode.ARM64

open Arm64 Crypto.Baseline
open PointEncode (Encoding)
open Crypto.ARM64.Imported (runDecoded InstructionObservation allPerm_true_iff)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Ed25519.FePow.ARM64 (fieldAt)
open Crypto.Ed25519.PointEncode.ARM64 (heldField slice_inside)
open Crypto.X25519.Add (fieldRegion)
open EthLib.Base.ByteOrder (ofLE)

theorem regionMember (a : Region) (valid : a.Valid) (delta : Nat) (inside : delta < a.bytes) :
    a.Contains (a.base + BitVec.ofNat 64 delta) := by
  have noWrap : a.base.toNat + delta < 2^64 := by
    unfold Region.Valid at valid
    omega
  have deltaFits : delta < 2^64 := by omega
  unfold Region.Contains
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt deltaFits, Nat.mod_eq_of_lt noWrap]
  omega

theorem PrefixPlacement.aligned {base : BitVec 64} {s : State} (g : PrefixPlacement base s) :
    s.spAligned = true := by
  rw [State.spAligned]
  have lo : s.sp.setWidth 4 = 0#4 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth]
    exact g.stackAligned
  have mask (x : BitVec 64) : x &&& 15#64 = (x.setWidth 4).zeroExtend 64 := by bv_kernel
  rw [mask, lo]
  rfl

private theorem bytesNoLazy (m : Arm64.Memory) (base : BitVec 64) (n : Nat)
    (grant : ∀ j < n, !m.isLazyFree (base + BitVec.ofNat 64 j) = true) :
    m.allNoLazyFree base n = true := by
  induction n generalizing base with
  | zero => rfl
  | succ n ih =>
    rw [Arm64.Memory.allNoLazyFree, Bool.and_eq_true]
    refine ⟨by simpa using grant 0 (by omega), ih _ ?_⟩
    intro j fit
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact grant (1 + j) (by omega)

theorem readSpan (m : Arm64.Memory) (base : BitVec 64) (n : Nat)
    (grant : ∀ j < n, m.canRead (base + BitVec.ofNat 64 j) 1 = true) :
    m.canRead base n = true := by
  rw [Arm64.Memory.canRead, Bool.and_eq_true, allPerm_true_iff]
  have byte (j : Nat) (fit : j < n) : ((m.perm (base + BitVec.ofNat 64 j)).r = true) ∧
      !m.isLazyFree (base + BitVec.ofNat 64 j) = true := by
    simpa [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree] using grant j fit
  exact ⟨fun j fit => (byte j fit).1, bytesNoLazy m base n (fun j fit => (byte j fit).2)⟩

theorem writeSpan (m : Arm64.Memory) (base : BitVec 64) (n : Nat)
    (grant : ∀ j < n, m.canWrite (base + BitVec.ofNat 64 j) 1 = true) :
    m.canWrite base n = true := by
  unfold Arm64.Memory.canWrite at *
  rw [allPerm_true_iff]
  intro j fit
  simpa [Arm64.Memory.allPerm] using grant j fit

theorem PrefixPlacement.readField {base : BitVec 64} {s : State} (g : PrefixPlacement base s)
    (offset : Nat) (fits : offset + 32 ≤ 352) : fieldReadable s offset := by
  intro i
  apply readSpan
  intro j inside
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact g.stackRead _ (regionMember (localSlots s) g.stackFits _ (by
    change offset + 8 * i.val + j < 352
    have := i.isLt
    omega))

theorem PrefixPlacement.writeField {base : BitVec 64} {s : State} (g : PrefixPlacement base s)
    (offset : Nat) (fits : offset + 32 ≤ 352) : fieldWritable s.mem (s.sp + BitVec.ofNat 64 offset) := by
  intro i
  apply writeSpan
  intro j inside
  rw [BitVec.add_assoc (s.sp + _), ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact g.stackWrite _ (regionMember (localSlots s) g.stackFits _ (by
    change offset + (8 * i.val + j) < 352
    have := i.isLt
    omega))

def nestedStack (s : State) (p : BitVec 64) : Prop :=
  (localSlots s).Contains p ∨ (mulScratch s).Contains p ∨
    (Crypto.Ed25519.FePow.ARM64.stackArea s).Contains p

structure DecoderStep (base : BitVec 64) (s out : FramedCPU) (events : List InstructionObservation) : Prop where
  native : LinkedExecution (imageAt base) s.cpu events out.cpu
  fpcr : out.fpcr = s.fpcr
  live : out.cpu.status = .Running
  stack : out.cpu.sp = s.cpu.sp
  output : out.cpu.readReg64 .x19 = s.cpu.readReg64 .x19
  sign : out.cpu.readReg64 .x20 = s.cpu.readReg64 .x20
  keeps : ∀ p, ¬nestedStack s.cpu p → out.cpu.mem.cells p = s.cpu.mem.cells p

theorem DecoderStep.append {base : BitVec 64} {s mid out : FramedCPU} {a b : List InstructionObservation}
    (first : DecoderStep base s mid a) (second : DecoderStep base mid out b) :
    DecoderStep base s out (a ++ b) := by
  refine ⟨first.native.append second.native, second.fpcr.trans first.fpcr, second.live,
    second.stack.trans first.stack, second.output.trans first.output, second.sign.trans first.sign, ?_⟩
  intro p h
  have outside : ¬nestedStack mid.cpu p := by
    simpa only [nestedStack, localSlots, mulScratch, Crypto.Ed25519.FePow.ARM64.stackArea, first.stack] using h
  exact (second.keeps p outside).trans (first.keeps p h)

theorem DecoderStep.readField {base : BitVec 64} {s out : FramedCPU} {events : List InstructionObservation}
    (run : DecoderStep base s out events) (context : PrefixContext base s.cpu) :
    PrefixContext base out.cpu := context.follow run.native run.stack

theorem DecoderStep.control {base : BitVec 64} {s out : FramedCPU} {code : List Instr} {events : List InstructionObservation}
    (run : FramedReplay (program base) s code events out)
    (live : out.cpu.status = .Running) (mem : out.cpu.mem = s.cpu.mem) (sp : out.cpu.sp = s.cpu.sp)
    (output : out.cpu.readReg64 .x19 = s.cpu.readReg64 .x19) (sign : out.cpu.readReg64 .x20 = s.cpu.readReg64 .x20) :
    DecoderStep base s out events :=
  ⟨run.toLinked (images := imageAt base) (tag := .decoder), run.frames, live, sp, output, sign,
    fun p _ => congrArg (·.cells p) mem⟩

theorem FieldRun.local {base : BitVec 64} {s out : FramedCPU} {i : Fin fieldStages.size}
    (run : FieldRun base i s out) (g : PrefixPlacement base s.cpu)
    (dst : LocalSlot (stageAt i).destination) : DecoderStep base s out run.events := by
  refine ⟨run.native, run.fpcr, run.abi.running, run.abi.stack, run.abi.output, run.abi.sign, ?_⟩
  intro p h
  apply run.keeps p
  · intro hit
    exact h (.inl ((g.localArgument dst).2.2 p hit).1)
  · intro hit
    rcases hit with ⟨_, mul⟩ | ⟨_, pow⟩
    · exact h (.inr (.inl mul))
    · exact h (.inr (.inr pow))

set_option maxHeartbeats 3000000 in
theorem CandidateValues.keep {s out : State} {ordinate : Encoding}
    (values : CandidateValues s ordinate) (mem : out.mem = s.mem) (sp : out.sp = s.sp) :
    CandidateValues out ordinate := by
  have h (n : Nat) : fieldAt out (localField out n).base = fieldAt s (localField s n).base := by
    simp only [localField, sp, fieldAt_memory mem]
  exact ⟨(h _).trans values.y, (h _).trans values.zero, (h _).trans values.one,
    (h _).trans values.root, (h _).trans values.v, (h _).trans values.u,
    (h _).trans values.test, (h _).trans values.positive, (h _).trans values.negative⟩

theorem FieldStore.keep {base : BitVec 64} {s out : State} {fields : RISCV64.Fields Encoding}
    (values : FieldStore base s fields) (mem : out.mem = s.mem) (sp : out.sp = s.sp) :
    FieldStore base out fields := by
  constructor
  · intro off valid
    simpa only [localField, sp, fieldAt_memory mem] using values.locals off valid
  · intro off valid
    simpa only [fieldAt_memory mem] using values.literals off valid

private theorem candidateFirst {s : State} {y : Encoding} (v : CandidateValues s y) :
    fieldXor s 224 128 = 0#64 ↔ ofLE (RISCV64.testValue y) = ofLE (RISCV64.positiveValue y) := by
  rw [fieldXor_eq_bytes, v.test, v.positive]
  exact ⟨congrArg ofLE, RISCV64.exactFieldBytes⟩

private theorem candidateSecond {s : State} {y : Encoding} (v : CandidateValues s y) :
    fieldXor s 224 192 = 0#64 ↔ ofLE (RISCV64.testValue y) = ofLE (RISCV64.negativeValue y) := by
  rw [fieldXor_eq_bytes, v.test, v.negative]
  exact ⟨congrArg ofLE, RISCV64.exactFieldBytes⟩

def rootTestsSegments (choice : Option (Bool × Encoding)) : List Segment :=
  [control .positive] ++
    match choice with
    | some (false, _) => [edge .first 532#64]
    | some (true, _) => [edge .first 460#64, edge .second 512#64]
    | none => [edge .first 460#64, edge .second 712#64]

def rootFinishSegments (frame : BitVec 64) (choice : Option (Bool × Encoding)) : List Segment :=
  match choice with
  | none => []
  | some (false, _) => [.field rootStage 0 (frame + 32#64)]
  | some (true, _) => [ordinaryField ⟨18, by decide⟩, control .correction,
      .field rootStage 0 (frame + 160#64)]

def rootSegments (frame : BitVec 64) (y : Encoding) : List Segment :=
  rootTestsSegments (RISCV64.selectedRoot y) ++ rootFinishSegments frame (RISCV64.selectedRoot y)

attribute [local irreducible] PointDecode.freeze PointDecode.mul candidateCalls RISCV64.testValue
  RISCV64.positiveValue RISCV64.negativeValue in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem rootTests {base : BitVec 64} {s : FramedCPU} {y : Encoding}
    (c : PrefixContext base s.cpu) (pc : s.cpu.pc = base + 404#64) (live : s.cpu.status = .Running)
    (values : CandidateValues s.cpu y) :
    ∃ out events, DecoderStep base s out events ∧ events.length ≤ 27 ∧ out.cpu.mem = s.cpu.mem ∧
      out.cpu.readReg64 .x21 = s.cpu.sp + 32#64 ∧
      out.cpu.pc = base + (match RISCV64.selectedRoot y with
        | none => 712#64
        | some (false, _) => 532#64
        | some (true, _) => 512#64) ∧
      ObservationFlow base s.cpu.sp (rootTestsSegments (RISCV64.selectedRoot y)) events := by
  let selected : FramedCPU := ⟨runDecoded [selectRoot 32] s.cpu, s.fpcr⟩
  obtain ⟨selectEvents, selectPath⟩ := selectRoot_framed base s live c.wrapper false pc
  obtain ⟨selectionPC, selectionMem, selectionSP, selectionLive, selectionOutput, selectionSign, selectionRoot⟩ :=
    selectRoot_effect s.cpu 32 (by decide)
  have selection : DecoderStep base s selected selectEvents :=
    .control selectPath (selectionLive.trans live) selectionMem selectionSP selectionOutput selectionSign
  have firstPC : selected.cpu.pc = base + 408#64 := by
    rw [show selected.cpu.pc = _ from selectionPC, pc]
    bv_omega
  have selContext := selection.readField c
  have selValues := values.keep selectionMem selectionSP
  let first : FramedCPU := ⟨runDecoded firstCheck selected.cpu, selected.fpcr⟩
  have firstLeft := selContext.slots.readField 224 (by decide)
  have firstRight := selContext.slots.readField 128 (by decide)
  obtain ⟨firstEvents, firstPath⟩ := firstCheck_framed base selected firstPC selection.live
    selContext.wrapper selContext.slots.aligned firstLeft firstRight
  obtain ⟨testedAt, testedMem, testedSP, testedLive, testedOutput, testedSign, testedRoot⟩ :=
    firstCheck_effect selected.cpu selContext.slots.aligned firstLeft firstRight
  have tested : DecoderStep base selected first firstEvents :=
    .control firstPath (testedLive.trans selection.live) testedMem testedSP testedOutput testedSign
  have atFirst : first.cpu.pc = base + 408#64 +
      (if fieldXor selected.cpu 224 128 = 0#64 then 124#64 else 52#64) := by
    exact testedAt.trans (congrArg (fun p => p + _) firstPC)
  have selTrace : ObservationFlow base s.cpu.sp [control .positive] selectEvents :=
    .single (controlTrace .positive rfl rfl selectPath pc rfl)
  have firstTrace {target : BitVec 64} (edgePC : first.cpu.pc = base + target) :
      ObservationFlow base s.cpu.sp [edge .first target] firstEvents :=
    .single (ControlTrace.branchAt .first firstPath firstPC selectionSP rfl edgePC (testedSP.trans selectionSP))
  by_cases ok : ofLE (RISCV64.testValue y) = ofLE (RISCV64.positiveValue y)
  · have same : fieldXor selected.cpu 224 128 = 0#64 := (candidateFirst selValues).mpr ok
    refine ⟨first, _, selection.append tested, ?_, testedMem.trans selectionMem, testedRoot.trans selectionRoot, ?_, ?_⟩
    · simp only [List.length_append, selectPath.count, firstPath.count]; decide +kernel
    · rw [RISCV64.selectedRoot, if_pos ok]
      change first.cpu.pc = base + 532#64
      rw [atFirst, if_pos same, BitVec.add_assoc]
      exact congrArg (fun n => base + n) (by decide +kernel : 408#64 + 124#64 = 532#64)
    · rw [RISCV64.selectedRoot, if_pos ok]
      exact selTrace.append (firstTrace (by rw [atFirst, if_pos same, BitVec.add_assoc]; rfl))
  · have unequal : fieldXor selected.cpu 224 128 ≠ 0#64 := fun h => ok ((candidateFirst selValues).mp h)
    have secondPC : first.cpu.pc = base + 460#64 := by
      rw [atFirst, if_neg unequal]
      bv_omega
    have checkedContext := tested.readField selContext
    have checkedValues := selValues.keep testedMem testedSP
    let second : FramedCPU := ⟨runDecoded secondCheck first.cpu, first.fpcr⟩
    have secondLeft := checkedContext.slots.readField 224 (by decide)
    have secondRight := checkedContext.slots.readField 192 (by decide)
    obtain ⟨secondEvents, secondPath⟩ := secondCheck_framed base first secondPC tested.live
      checkedContext.wrapper checkedContext.slots.aligned secondLeft secondRight
    obtain ⟨checkedAt, checkedMem, checkedSP, checkedLive, checkedOutput, checkedSign, checkedRoot⟩ :=
      secondCheck_effect first.cpu checkedContext.slots.aligned secondLeft secondRight
    have checked : DecoderStep base first second secondEvents :=
      .control secondPath (checkedLive.trans tested.live) checkedMem checkedSP checkedOutput checkedSign
    have atSecond : second.cpu.pc = base + 460#64 +
        (if fieldXor first.cpu 224 192 ≠ 0#64 then 252#64 else 52#64) :=
      checkedAt.trans (congrArg (fun p => p + _) secondPC)
    have secondTrace {target : BitVec 64} (edgePC : second.cpu.pc = base + target) :
        ObservationFlow base s.cpu.sp [edge .second target] secondEvents :=
      .single (ControlTrace.branchAt .second secondPath secondPC (testedSP.trans selectionSP) rfl edgePC
        (checkedSP.trans (testedSP.trans selectionSP)))
    have traceCount : (selectEvents ++ firstEvents ++ secondEvents).length ≤ 27 := by
      simp only [List.length_append, selectPath.count, firstPath.count, secondPath.count]
      decide +kernel
    by_cases correct : ofLE (RISCV64.testValue y) = ofLE (RISCV64.negativeValue y)
    · have same : fieldXor first.cpu 224 192 = 0#64 := (candidateSecond checkedValues).mpr correct
      have finishPC : second.cpu.pc = base + 512#64 := by
        rw [atSecond, if_neg (not_not_intro same), BitVec.add_assoc]; rfl
      rw [RISCV64.selectedRoot, if_neg ok, if_pos correct]
      exact ⟨second, _, (selection.append tested).append checked, traceCount,
        checkedMem.trans (testedMem.trans selectionMem), checkedRoot.trans (testedRoot.trans selectionRoot),
        finishPC, (selTrace.append (firstTrace secondPC)).append (secondTrace finishPC)⟩
    · have notSame : fieldXor first.cpu 224 192 ≠ 0#64 := fun h => correct ((candidateSecond checkedValues).mp h)
      have finishPC : second.cpu.pc = base + 712#64 := by
        rw [atSecond, if_pos notSame, BitVec.add_assoc]; rfl
      rw [RISCV64.selectedRoot, if_neg ok, if_neg correct]
      exact ⟨second, _, (selection.append tested).append checked, traceCount,
        checkedMem.trans (testedMem.trans selectionMem), checkedRoot.trans (testedRoot.trans selectionRoot),
        finishPC, (selTrace.append (firstTrace secondPC)).append (secondTrace finishPC)⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem rootFreeze {base : BitVec 64} {s : FramedCPU} {y : Encoding}
    (c : PrefixContext base s.cpu) (pc : s.cpu.pc = base + 404#64) (live : s.cpu.status = .Running)
    (values : CandidateValues s.cpu y) {fields : RISCV64.Fields Encoding}
    (store : FieldStore base s.cpu fields) :
    ∃ out events, DecoderStep base s out events ∧ events.length ≤ 2 * (childInstructionBound + 8) + 28 ∧
      (match checkRoot (candidateCalls y) with
      | none => out.cpu.pc = base + 712#64
      | some x => out.cpu.pc = base + 544#64 ∧ fieldAt out.cpu (localField out.cpu 96).base = x) ∧
      fieldAt out.cpu (localField out.cpu 0).base = y ∧
      fieldAt out.cpu (localField out.cpu 288).base = PointDecode.zero ∧
      ObservationFlow base s.cpu.sp (rootSegments s.cpu.sp y) events := by
  obtain ⟨checked, front, run, frontCount, mem, selected, site, observed⟩ := rootTests c pc live values
  have current := run.readField c
  have atChecked := values.keep mem run.stack
  have checkedStore := store.keep mem run.stack
  rw [← RISCV64.selectedRoot_reference]
  unfold rootSegments
  cases choice : RISCV64.selectedRoot y with
  | none =>
    rw [choice] at site observed
    exact ⟨checked, front, run, by omega, site, atChecked.y, atChecked.zero, observed⟩
  | some answer =>
    obtain ⟨correction, raw⟩ := answer
    rw [choice] at site observed
    have hRaw := RISCV64.rootChoiceBytes choice
    have finish {u : FramedCPU} {events : List InstructionObservation} {steps : List Segment}
        (step : DecoderStep base s u events) (count : events.length ≤ childInstructionBound + 8 + 28)
        (place : PrefixContext base u.cpu)
        (atFreeze : u.cpu.pc = base + BitVec.ofNat 64 (stageAt rootStage).startPC)
        (off : Nat) (offset : off = 32 ∨ off = 160)
        (pointer : u.cpu.readReg64 .x21 = u.cpu.sp + BitVec.ofNat 64 off)
        (input : fieldAt u.cpu (localField u.cpu off).base = raw)
        (ordinate : fieldAt u.cpu (localField u.cpu 0).base = y)
        (zero : fieldAt u.cpu (localField u.cpu 288).base = PointDecode.zero)
        (seen : ObservationFlow base s.cpu.sp steps events) :
        ∃ out events, DecoderStep base s out events ∧ events.length ≤ 2 * (childInstructionBound + 8) + 28 ∧
          (out.cpu.pc = base + 544#64 ∧ fieldAt out.cpu (localField out.cpu 96).base = freeze raw) ∧
          fieldAt out.cpu (localField out.cpu 0).base = y ∧
          fieldAt out.cpu (localField out.cpu 288).base = PointDecode.zero ∧
          ObservationFlow base s.cpu.sp (steps ++ [.field rootStage 0 (s.cpu.sp + BitVec.ofNat 64 off)]) events := by
      obtain ⟨out, call, converted⟩ := place.selectedRoot step.live atFreeze off pointer offset
      have phase := step.append (call.local place.slots (by decide))
      have save (off : Nat) (align : off % 32 = 0) (fits : off + 32 ≤ 352) (outside : 96 ≠ off) :
          fieldAt out.cpu (localField out.cpu off).base = fieldAt u.cpu (localField u.cpu off).base := by
        rw [show (localField out.cpu off).base = (localField u.cpu off).base by simp only [localField, call.abi.stack]]
        apply heldField (region := localField u.cpu off) (place.slots.localRegion off align fits).1 rfl
        intro p hit
        apply call.keeps p
        · intro other
          exact place.slots.localsDisjoint 96 off (by decide) align (by decide) fits outside p ⟨other, hit⟩
        · intro h
          rcases h with ⟨op, _⟩ | ⟨op, _⟩ <;> cases op
      exact ⟨out, _, phase, by have h := call.count; rw [List.length_append]; omega, ⟨call.abi.returns, converted.trans (congrArg freeze input)⟩,
        (save 0 (by decide) (by decide) (by decide)).trans ordinate,
        (save 288 (by decide) (by decide) (by decide)).trans zero,
        seen.append (.single (rootTrace call.observed step.stack pointer))⟩
    cases correction with
    | false =>
      have source : checked.cpu.readReg64 .x21 = checked.cpu.sp + BitVec.ofNat 64 32 := by
        rw [selected, run.stack]
      exact finish run (by omega) current site 32 (.inl rfl) source
        (atChecked.root.trans hRaw.symm) atChecked.y atChecked.zero observed
    | true =>
      let i : Fin fieldStages.size := ⟨18, by decide⟩
      have localStage : LocalStage i := by decide
      obtain ⟨fixed, ⟨mulRun⟩⟩ := current.stage (i := i) localStage run.live site checkedStore.exponent
      have multiplication := mulRun.local current.slots (by decide)
      have next := multiplication.readField current
      have fixedStore := checkedStore.update current localStage mulRun
      have atSelect : fixed.cpu.pc = base + 528#64 := mulRun.abi.returns
      let chosen : FramedCPU := ⟨runDecoded [selectRoot 160] fixed.cpu, fixed.fpcr⟩
      obtain ⟨selectEvents, selectPath⟩ := selectRoot_framed base fixed multiplication.live next.wrapper true atSelect
      obtain ⟨selectPC, selectMem, selectSP, selectLive, selectOutput, selectSign, selectSource⟩ :=
        selectRoot_effect fixed.cpu 160 (by decide)
      have selection : DecoderStep base fixed chosen selectEvents :=
        .control selectPath (selectLive.trans multiplication.live) selectMem selectSP selectOutput selectSign
      have observed' := (observed.append (.single (ordinaryTrace mulRun.observed run.stack
        (by decide) (by decide) (by decide)))).append
        (.single (controlTrace .correction rfl rfl selectPath atSelect (multiplication.stack.trans run.stack)))
      have afterSelect := selection.readField next
      have atFreeze : chosen.cpu.pc = base + BitVec.ofNat 64 (stageAt rootStage).startPC := by
        rw [show chosen.cpu.pc = _ from selectPC, atSelect, BitVec.add_assoc]
        rfl
      have source : chosen.cpu.readReg64 .x21 = chosen.cpu.sp + BitVec.ofNat 64 160 := by
        rw [show chosen.cpu.readReg64 .x21 = _ from selectSource, selection.stack]
      have fixedRoot := fixedStore.locals 160 (by decide)
      change fieldAt fixed.cpu (localField fixed.cpu 160).base =
        mul (fields 32) RISCV64.fieldOperations.sqrtMinusOne at fixedRoot
      rw [← checkedStore.locals 32 (by decide), atChecked.root] at fixedRoot
      have readyRoot : fieldAt chosen.cpu (localField chosen.cpu 160).base = raw := by
        simp only [localField, selection.stack, fieldAt_memory (show chosen.cpu.mem = _ from selectMem)]
        exact fixedRoot.trans hRaw.symm
      have fixedY := fixedStore.locals 0 (by decide)
      change fieldAt fixed.cpu (localField fixed.cpu 0).base = fields 0 at fixedY
      have readyY : fieldAt chosen.cpu (localField chosen.cpu 0).base = y := by
        simp only [localField, selection.stack, fieldAt_memory (show chosen.cpu.mem = _ from selectMem)]
        exact fixedY.trans ((checkedStore.locals 0 (by decide)).symm.trans atChecked.y)
      have fixedZero := fixedStore.locals 288 (by decide)
      change fieldAt fixed.cpu (localField fixed.cpu 288).base = fields 288 at fixedZero
      have readyZero : fieldAt chosen.cpu (localField chosen.cpu 288).base = PointDecode.zero := by
        simp only [localField, selection.stack, fieldAt_memory (show chosen.cpu.mem = _ from selectMem)]
        exact fixedZero.trans ((checkedStore.locals 288 (by decide)).symm.trans atChecked.zero)
      exact finish ((run.append multiplication).append selection) (by
        have work := mulRun.count
        simp only [List.length_append, selectPath.count]
        change _ + _ + 1 ≤ _
        omega) afterSelect atFreeze 160 (.inr rfl) source readyRoot readyY readyZero observed'

end Crypto.Ed25519.PointDecode.ARM64
