import Proofs.Ed25519PointDecode.ARM64Original

namespace Crypto.Ed25519.PointDecode.ARM64

open Arm64 Crypto.Baseline
open PointEncode (Encoding)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Ed25519.FePow.ARM64 (fieldAt)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_inside slice_valid)
open EthLib.Base.ByteOrder (ofLE toLE)

theorem result_eq {s u : State} (dst : u.readReg64 .x19 = s.readReg64 .x1) :
    resultArea u = callerOutput s := congrArg (fun p => (⟨p, 128⟩ : Region)) dst

def CheckedResult (base : BitVec 64) (s : State) (out : State) :
    Option (Encoding × Encoding × Encoding × Encoding) → Prop
  | none => out.pc = base + 712#64
  | some (x, y, z, t) =>
    out.pc = base + 704#64 ∧ fieldAt out (s.readReg64 .x1) = x ∧
    fieldAt out (s.readReg64 .x1 + 32#64) = y ∧ fieldAt out (s.readReg64 .x1 + 64#64) = z ∧
    fieldAt out (s.readReg64 .x1 + 96#64) = t

def bodyInstructionBound : Nat := 23 * (childInstructionBound + 8) + 128

def bodySegmentsFor (number : Nat) (frame dst : BitVec 64) : List Segment :=
  if PointEncode.prime ≤ number % 2^255 then [] else
    let y := toLE 32 (number % 2^255)
    let bit := number / 2^255
    [control .initialize, .prefixChain] ++ rootSegments frame y ++
      match checkRoot (candidateCalls y) with
      | none => []
      | some x => signSegments bit x ++
        match signCalls bit x with
        | none => []
        | some _ => writeSegments dst

def bodySegments (s : State) : List Segment :=
  bodySegmentsFor (canonicalInteger s) (frameArea s).base (s.readReg64 .x1)

structure BodyTrace (base : BitVec 64) (s : FramedCPU) (events : List InstructionObservation) : Prop where
  parts : ∃ front back, EntryTrace base s front ∧
    ObservationFlow base (frameArea s.cpu).base (bodySegments s.cpu) back ∧ events = front ++ back

attribute [local irreducible] bodySegmentsFor canonicalInteger in
set_option maxHeartbeats 2000000 in
theorem BodyTrace.paired {base : BitVec 64} {s t : FramedCPU} {a b : List InstructionObservation}
    (first : BodyTrace base s a) (second : BodyTrace base t b)
    (g : RangeInvocation s.cpu) (h : RangeInvocation t.cpu)
    (pc : s.cpu.pc = t.cpu.pc) (sp : s.cpu.sp = t.cpu.sp)
    (src : s.cpu.readReg64 .x0 = t.cpu.readReg64 .x0) (dst : s.cpu.readReg64 .x1 = t.cpu.readReg64 .x1)
    (bytes : canonicalInteger s.cpu = canonicalInteger t.cpu) : a = b := by
  obtain ⟨a1, a2, entry, body, eq⟩ := first.parts
  obtain ⟨b1, b2, entry', body', eq'⟩ := second.parts
  have frame : (frameArea s.cpu).base = (frameArea t.cpu).base := by simp only [frameArea, sp]
  have same : bodySegments s.cpu = bodySegments t.cpu := by
    exact congrArg₂ (fun n (pair : BitVec 64 × BitVec 64) => bodySegmentsFor n pair.1 pair.2) bytes
      (congrArg₂ Prod.mk frame dst)
  rw [← frame, ← same] at body'
  rw [eq, eq', entry.paired entry' g h pc sp src (rangePublic g h pc sp bytes), body.paired body']

structure DecoderBody (base : BitVec 64) (s out : FramedCPU) (events : List InstructionObservation)
    (outcome : Option (Encoding × Encoding × Encoding × Encoding)) : Prop where
  count : events.length ≤ bodyInstructionBound
  native : LinkedExecution (imageAt base) s.cpu events out.cpu
  observed : BodyTrace base s events
  fpcr : out.fpcr = s.fpcr
  live : out.cpu.status = .Running
  sp : out.cpu.sp = (frameArea s.cpu).base
  saved : ∀ p, (savedArea s.cpu).Contains p → out.cpu.mem.cells p = (savedFrame s.cpu).mem.cells p
  keeps : ∀ p, ¬(storageArea s.cpu).Contains p →
    (outcome.isNone ∨ ¬(callerOutput s.cpu).Contains p) → out.cpu.mem.cells p = s.cpu.mem.cells p
  result : CheckedResult base s.cpu out.cpu outcome

theorem CallerGeometry.beforeWrites {base : BitVec 64} {s ready out : FramedCPU} {events : List InstructionObservation}
    (g : CallerGeometry base s.cpu) (readyCPU : ready.cpu = readyState s.cpu)
    (path : DecoderStep base ready out events) :
    out.cpu.sp = (frameArea s.cpu).base ∧
    (∀ p, (savedArea s.cpu).Contains p → out.cpu.mem.cells p = (savedFrame s.cpu).mem.cells p) ∧
    (∀ p, ¬(storageArea s.cpu).Contains p → out.cpu.mem.cells p = s.cpu.mem.cells p) := by
  have stack : ready.cpu.sp = (frameArea s.cpu).base := (congrArg State.sp readyCPU).trans (readyStack g.range)
  refine ⟨path.stack.trans stack, ?_, ?_⟩
  · intro p h
    refine (path.keeps p (savedOutsideNested g.storage stack p h)).trans ?_
    rw [readyCPU]
    exact readyState_saved g.range p h
  · intro p outside
    refine (path.keeps p (fun hit => outside (nestedInside g.storage stack p hit))).trans ?_
    rw [readyCPU]
    apply readyState_keeps g.range
    · exact fun h => outside (saveInside g.storage p h)
    · exact fun h => outside (frameInside g.storage p (ordinateInFrame g.range p h))

attribute [local irreducible] PointDecode.freeze PointDecode.mul PointDecode.sub candidateCalls signCalls checkRoot in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
theorem CallerGeometry.decodeBody {base : BitVec 64} {s : FramedCPU}
    (g : CallerGeometry base s.cpu) (pc : s.cpu.pc = base) (live : s.cpu.status = .Running) :
    ∃ out events, DecoderBody base s out events (decodeCalls (rawEncoding s.cpu)) := by
  let ready : FramedCPU := ⟨readyState s.cpu, s.fpcr⟩
  have atGuard := rangeFromEntry_effect s.cpu g.range
  have atReady : ready.cpu.pc = base + (if PointEncode.prime ≤ canonicalInteger s.cpu % 2^255 then 712#64 else 92#64) :=
    atGuard.2.1.trans (congrArg (fun p => p + _) pc)
  have readyLive : ready.cpu.status = .Running := atGuard.2.2.2.2.trans live
  have readySP : ready.cpu.sp = (frameArea s.cpu).base := readyStack g.range
  have readyDst : ready.cpu.readReg64 .x19 = s.cpu.readReg64 .x1 := readyState_output g.range
  have readySign : (ready.cpu.readReg64 .x20).toNat = originalSign s.cpu := readyState_sign g.range
  have readyY : fieldAt ready.cpu (localField ready.cpu 0).base = originalOrdinate s.cpu := readyState_ordinate g.range
  obtain ⟨startEvents, started, startCount, entryObserved⟩ := readyState_replay g.range pc live g.fields.wrapper
  have ctx := g.fields.transport started rfl (readySP.trans (addressState_sp _).symm)
  have place := g.result.transport started rfl (readySP.trans (addressState_sp _).symm)
    (readyDst.trans (addressState_output _).symm)
  have rootY : y (rawEncoding s.cpu) = canonicalInteger s.cpu % 2^255 := by
    unfold y
    rw [rawEncoding_value]
  have rootSign : sign (rawEncoding s.cpu) = originalSign s.cpu := by
    unfold sign originalSign
    rw [rawEncoding_value]
  have ordinateDef : toLE 32 (canonicalInteger s.cpu % 2^255) = originalOrdinate s.cpu := rfl
  have signDef : canonicalInteger s.cpu / 2^255 = originalSign s.cpu := rfl
  by_cases invalid : PointEncode.prime ≤ canonicalInteger s.cpu % 2^255
  · have outcome : decodeCalls (rawEncoding s.cpu) = none := by
      simp only [decodeCalls, rootY, if_pos invalid]
    rw [outcome]
    have onlyEntry : BodyTrace base s startEvents := by
      refine ⟨startEvents, [], entryObserved, ?_, by rw [List.append_nil]⟩
      rw [bodySegments, bodySegmentsFor, if_pos invalid]
      exact .nil
    refine ⟨ready, startEvents, by unfold bodyInstructionBound; omega, started, onlyEntry, rfl,
      readyLive, readySP, readyState_saved g.range, ?_, ?_⟩
    · intro p outer _
      apply readyState_keeps g.range
      · exact fun h => outer (saveInside g.storage p h)
      · exact fun h => outer (frameInside g.storage p (ordinateInFrame g.range p h))
    · change ready.cpu.pc = base + 712#64
      rw [atReady, if_pos invalid]
  · have startPC : ready.cpu.pc = base + 92#64 := by rw [atReady, if_neg invalid]
    obtain ⟨init, initEvents, prepared⟩ := initializeRun ctx startPC readyLive readyY
    have initStore := FieldStore.fromMemory (g.keptLiterals prepared.step readySP g.readyLiterals)
    obtain ⟨candidate, prefixEvents, built⟩ := runPrefix prepared.context prepared.firstPC prepared.step.live initStore 18 (by decide)
    have values := built.store.candidate prepared.zero prepared.one
    rw [prepared.yBytes] at values
    have candidateStep := prepared.step.append built.step
    obtain ⟨checked, rootEvents, tested, rootCount, root, yBytes, zBytes, rootObserved⟩ :=
      rootFreeze built.context built.pc built.live values built.store
    have checkedStep := candidateStep.append tested
    have initSP : init.cpu.sp = (frameArea s.cpu).base := prepared.step.stack.trans readySP
    have candidateSP : candidate.cpu.sp = (frameArea s.cpu).base := candidateStep.stack.trans readySP
    have firstObserved : ObservationFlow base (frameArea s.cpu).base
        [control .initialize, .prefixChain] (initEvents ++ prefixEvents) := by
      have constants := prepared.observed
      rw [readySP] at constants
      exact (ObservationFlow.single constants).append (.single ⟨init, built.observed, initSP⟩)
    rw [candidateSP] at rootObserved
    have checkedObserved := firstObserved.append rootObserved
    have checkedSP : checked.cpu.sp = (frameArea s.cpu).base := checkedStep.stack.trans readySP
    have frameResult (out events) (step : DecoderStep base ready out events)
        (count : events.length ≤ 22 * (childInstructionBound + 8) + 49) (reject : out.cpu.pc = base + 712#64)
        (trace : ObservationFlow base (frameArea s.cpu).base (bodySegments s.cpu) events) :
        DecoderBody base s out (startEvents ++ events) none := by
      obtain ⟨sp, saved, outside⟩ := g.beforeWrites (s := s) (ready := ready) rfl step
      exact ⟨by rw [List.length_append]; unfold bodyInstructionBound; omega, started.append step.native, ⟨startEvents, events, entryObserved, trace, rfl⟩, step.fpcr, step.live, sp, saved, fun p h _ => outside p h, reject⟩
    cases square : checkRoot (candidateCalls (originalOrdinate s.cpu)) with
    | none =>
      rw [square] at root
      have outcome : decodeCalls (rawEncoding s.cpu) = none := by
        simp only [decodeCalls, rootY, if_neg invalid]
        change (checkRoot (candidateCalls (originalOrdinate s.cpu))).bind _ = _
        rw [square]
        rfl
      rw [outcome]
      exact ⟨checked, _, frameResult checked _ checkedStep (by
        have front := prepared.count
        have middle := built.count
        simp only [List.length_append]
        omega) root (by
          simp only [bodySegments, bodySegmentsFor, if_neg invalid, ordinateDef, signDef, square, List.append_nil]
          exact checkedObserved)⟩
    | some x =>
      rw [square] at root
      have rootSignNat : (checked.cpu.readReg64 .x20).toNat = originalSign s.cpu :=
        (congrArg BitVec.toNat checkedStep.sign).trans readySign
      have checkedCtx := checkedStep.readField ctx
      have checkedStore := FieldStore.fromMemory (g.keptLiterals checkedStep readySP g.readyLiterals)
      obtain ⟨signed, signEvents, adjusted, signCount, signResult, signedY, signObserved⟩ := runSign checkedCtx root.1 checkedStep.live root.2
        yBytes zBytes rootSignNat (originalSign_binary _) checkedStore
      have preWrite := checkedStep.append adjusted
      rw [checkedSP] at signObserved
      have signObserved' := checkedObserved.append signObserved
      have eqResult : decodeCalls (rawEncoding s.cpu) =
          (signCalls (originalSign s.cpu) x).bind
            (fun x => some (x, originalOrdinate s.cpu, PointDecode.one, PointDecode.mul x (originalOrdinate s.cpu))) := by
        simp only [decodeCalls, rootY, rootSign, if_neg invalid]
        change (checkRoot (candidateCalls (originalOrdinate s.cpu))).bind _ = _
        rw [square]
        rfl
      rw [eqResult]
      cases accepted : signCalls (originalSign s.cpu) x with
      | none =>
        simp only [Option.bind_none]
        rw [accepted] at signResult
        exact ⟨signed, _, frameResult signed _ preWrite (by
          have front := prepared.count
          have middle := built.count
          simp only [List.length_append]
          omega) signResult (by
            simp only [bodySegments, bodySegmentsFor, if_neg invalid, ordinateDef, signDef, square, accepted, List.append_nil, List.append_assoc]
            simpa only [List.append_assoc] using signObserved')⟩
      | some v =>
        simp only [Option.bind_some]
        rw [accepted] at signResult
        have placeNow := place.follow preWrite.native preWrite.stack preWrite.output
        obtain ⟨out, back, wrote⟩ := writePoint (preWrite.readField ctx) placeNow signResult.1 preWrite.live
          signResult.2 signedY
        obtain ⟨signedSP, keptSaved, keptOuter⟩ := g.beforeWrites (s := s) (ready := ready) rfl preWrite
        have dst := preWrite.output.trans readyDst
        have sameResult := result_eq dst
        have outputObserved := wrote.observed
        rw [signedSP, dst] at outputObserved
        have trace := signObserved'.append outputObserved
        have flow : ObservationFlow base (frameArea s.cpu).base (bodySegments s.cpu)
            (initEvents ++ prefixEvents ++ rootEvents ++ signEvents ++ back) := by
          simp only [bodySegments, bodySegmentsFor, if_neg invalid, ordinateDef, signDef, square, accepted, List.append_assoc]
          simpa only [List.append_assoc] using trace
        have assembled : BodyTrace base s (startEvents ++ (initEvents ++ prefixEvents ++ rootEvents ++ signEvents ++ back)) :=
          ⟨startEvents, _, entryObserved, flow, rfl⟩
        refine ⟨out, _, ?_, (started.append preWrite.native).append wrote.native,
          (by simpa only [List.append_assoc] using assembled), wrote.fpcr.trans preWrite.fpcr,
          wrote.live, wrote.stack.trans signedSP, ?_, ?_, ?_⟩
        · have front := prepared.count
          have middle := built.count
          have tail := wrote.count
          simp only [List.length_append, bodyInstructionBound]
          omega
        · intro p h
          refine (wrote.keeps p ?_ ?_).trans (keptSaved p h)
          · intro hit
            exact g.outputSeparate p ⟨saveInside g.storage p h, sameResult ▸ hit⟩
          · exact fun hit => savedOutsideNested g.storage signedSP p h (.inr (.inl hit))
        · intro p stack outside
          refine (wrote.keeps p ?_ ?_).trans (keptOuter p stack)
          · rcases outside with impossible | separate
            · change false = true at impossible
              cases impossible
            · exact fun hit => separate (sameResult ▸ hit)
          · exact fun hit => stack (nestedInside g.storage signedSP p (.inr (.inl hit)))
        · change out.cpu.pc = base + 704#64 ∧ fieldAt out.cpu (s.cpu.readReg64 .x1) = v ∧
            fieldAt out.cpu (s.cpu.readReg64 .x1 + 32#64) = originalOrdinate s.cpu ∧
            fieldAt out.cpu (s.cpu.readReg64 .x1 + 64#64) = PointDecode.one ∧
            fieldAt out.cpu (s.cpu.readReg64 .x1 + 96#64) = PointDecode.mul v (originalOrdinate s.cpu)
          refine ⟨wrote.pc, ?_, ?_, ?_, ?_⟩
          · simpa only [dst] using wrote.xValue
          · simpa only [dst] using wrote.yValue
          · simpa only [dst] using wrote.zValue
          · simpa only [dst] using wrote.tValue

end Crypto.Ed25519.PointDecode.ARM64
