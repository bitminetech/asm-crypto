import Proofs.Ed25519PointDecode.RISCV64FreezeSelection

namespace Crypto.Ed25519.PointDecode.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.Poly1305.RISCV64 (execute dataEvents)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace observePolyCode observePolyCode_length)
open Crypto.Ed25519.FePow.RISCV64 (fieldAt)
open EthLib.Base.ByteOrder (ofLE)
open PointEncode (Encoding)

def rootFinishParts (y : Encoding) (corrected : Bool) : List Part :=
  rootTestParts y ++ (if corrected then [.field ⟨18, by decide⟩, .control .selectCorrected] else []) ++
    [.field freezeSelection (selectedOffset corrected)]

structure FrozenRoot (base : Addr) (scope : BorrowScope) (s out : CPU)
    (raw : Encoding) (events : List (List Access)) (original : CPU) (parts : List Part) : Prop where
  path : BorrowedSailTrace scope.protected s events out
  observed : PublicTrace base original parts events
  count : events.length ≤ 2 * fieldStageBound + 65
  context : PrefixContext base scope out
  pc : out.pc = base + 420#64
  stack : out.reg 2#5 = s.reg 2#5
  output : out.reg 8#5 = s.reg 8#5
  sign : out.reg 9#5 = s.reg 9#5
  root : fieldAt out (localField out 96).base = freeze raw
  memory : ∀ p, ¬(localField s 96).Contains p → ¬(localField s 160).Contains p →
    ¬(powerScratch s).Contains p →
    out.mem.cells p = s.mem.cells p

attribute [local irreducible] mul fieldOperations in
set_option maxHeartbeats 600000 in
theorem rootChoiceBytes {y raw : Encoding} {corrected : Bool}
    (hit : selectedRoot y = some (corrected, raw)) :
    raw = if corrected then mul (candidateCalls y).root fieldOperations.sqrtMinusOne else (candidateCalls y).root := by
  unfold selectedRoot at hit
  generalize candidateCalls y = c at hit ⊢
  split at hit
  · have pair := Option.some.inj hit
    have flag : false = corrected := congrArg Prod.fst pair
    have bytes : c.root = raw := congrArg Prod.snd pair
    rw [← flag]
    exact bytes.symm
  · split at hit
    · have pair := Option.some.inj hit
      have flag : true = corrected := congrArg Prod.fst pair
      have bytes : mul c.root fieldOperations.sqrtMinusOne = raw := congrArg Prod.snd pair
      rw [← flag]
      exact bytes.symm
    · cases hit

theorem FieldStore.fromMemory (base : Addr) (s : CPU)
    (literals : ∀ offset, SourceSlot (.literal offset) →
      fieldAt s (base + BitVec.ofNat 64 offset) = literalValue fieldOperations offset) :
    FieldStore base s (fun offset => fieldAt s (localField s offset).base) :=
  ⟨fun _ _ => rfl, literals⟩

set_option maxRecDepth 16000 in
theorem freezeRootAfterChecks {base : Addr} {root : BorrowScope} {s original : CPU} {y raw : Encoding} {corrected : Bool}
    (ctx : PrefixContext base root s) (pc : s.pc = base + 292#64) (values : CandidateValues s y)
    (choice : selectedRoot y = some (corrected, raw))
    (literals : ∀ offset, SourceSlot (.literal offset) →
      fieldAt s (base + BitVec.ofNat 64 offset) = literalValue fieldOperations offset)
    (firstData : let selected := execute (selectRoot 32) s
      ∀ a ∈ dataEvents firstCheck selected, a.permitted selected.mem = true ∧ RAMWindow a.span.1 a.span.2)
    (secondData : let compared := execute firstCheck (execute (selectRoot 32) s)
      ∀ a ∈ dataEvents secondCheck compared, a.permitted compared.mem = true ∧ RAMWindow a.span.1 a.span.2)
    (frame : s.reg 2#5 = localStack original) :
    ∃ out events, FrozenRoot base root s out raw events original (rootFinishParts y corrected) := by
  have baseEven : base.toNat % 2 = 0 := by have := ctx.placement.baseAligned; omega
  obtain ⟨checked, checksEvents, checks, checksCount, checkedMem, checkedSP, checkedOutput, checkedSign, source, branch, checkTrace⟩ :=
    rootTestsSail ctx.wrapper baseEven pc ctx.rights values firstData secondData frame
  rw [choice] at branch
  have context := ctx.follow checks checkedSP
  have candidate := values.memo checkedMem checkedSP
  have literal off fit : fieldAt checked (base + BitVec.ofNat 64 off) = literalValue fieldOperations off :=
    (fieldAt_memory checkedMem _).trans (literals off fit)
  have rawBytes := rootChoiceBytes choice
  cases corrected with
  | false =>
    have selectPC : checked.pc = base + 412#64 := branch
    have pointer : checked.reg 18#5 = (localField checked (selectedOffset false)).base := by
      rw [source, ← checkedSP]
      rfl
    have bytes : fieldAt checked (localField checked (selectedOffset false)).base = raw :=
      candidate.root.trans rawBytes.symm
    obtain ⟨out, events, path, count, outContext, outPC, outSP, outOutput, outSign, value, keeps, observed⟩ :=
      freezeSelectedRootSail context selectPC false pointer bytes
    have sameStack := checkedSP.trans frame
    have foreign : PublicTrace base original [.field freezeSelection (selectedOffset false)] events :=
      .single (.field observed sameStack (fun bad => nomatch bad) (fun _ => by simpa only [localField, sameStack] using pointer) (fun bad => nomatch bad))
    have observedAll := checkTrace.append foreign
    refine ⟨out, checksEvents ++ events, checks.append path, ?_, ?_, outContext, outPC,
      outSP.trans checkedSP, outOutput.trans checkedOutput, outSign.trans checkedSign, value, ?_⟩
    · simpa only [rootFinishParts, Bool.false_eq_true, if_false, List.append_nil] using observedAll
    · simp only [List.length_append]
      omega
    intro p localArea _ nestedArea
    have localOut : ¬(localField checked 96).Contains p := by
      simpa only [localField, checkedSP] using localArea
    have nested : ¬(powerScratch checked).Contains p := by simpa only [powerScratch, checkedSP] using nestedArea
    exact (keeps p localOut nested).trans (congrArg (·.cells p) checkedMem)
  | true =>
    let correction : Fin candidateStages.size := ⟨18, by decide⟩
    have site : checked.pc = base + BitVec.ofNat 64 (stageAt correction).startPC := branch
    have admitted : LocalStage correction := by decide
    have store := FieldStore.fromMemory base checked literal
    obtain ⟨fixed, mulEvents, multiply⟩ := context.stage store admitted site
    have memory := store.update admitted site context.placement context.powScratch multiply
    have fixedRoot : fieldAt fixed (localField fixed 160).base = raw := by
      have actual := memory.locals 160 (by decide)
      change fieldAt fixed (localField fixed 160).base =
        mul (fieldAt checked (localField checked 32).base) fieldOperations.sqrtMinusOne at actual
      rw [candidate.root] at actual
      exact actual.trans rawBytes.symm
    have beforeSelect := context.follow multiply.sail multiply.sp
    have correctionDone : fixed.pc = base + 408#64 := multiply.pc
    have select := selectRootSail true beforeSelect.wrapper correctionDone
      (evenSite baseEven (by decide) correctionDone) beforeSelect.rights
    let selected := execute (selectRoot 160) fixed
    obtain ⟨selectedPC, selectedMem, selectedSP, selectedOutput, selectedSign, selectedSource⟩ :=
      selectRoot_effect fixed 160#64
    have freezeSite : selected.pc = base + 412#64 := by
      change selected.pc = fixed.pc + 4#64 at selectedPC
      rw [selectedPC, correctionDone, BitVec.add_assoc]
      rfl
    have pointer : selected.reg 18#5 = (localField selected (selectedOffset true)).base := by
      rw [show selected.reg 18#5 = _ from selectedSource]
      simp only [localField, show selected.reg 2#5 = _ from selectedSP]
      rfl
    have selectedRootBytes : fieldAt selected (localField selected (selectedOffset true)).base = raw := by
      simp only [localField, fieldAt_memory (show selected.mem = _ from selectedMem), show selected.reg 2#5 = _ from selectedSP]
      exact fixedRoot
    have selectedContext := beforeSelect.follow select selectedSP
    obtain ⟨out, events, path, count, outContext, outPC, outSP, outOutput, outSign, value, keeps, observed⟩ :=
      freezeSelectedRootSail selectedContext freezeSite true pointer selectedRootBytes
    have stack : selected.reg 2#5 = s.reg 2#5 := selectedSP.trans (multiply.sp.trans checkedSP)
    have mulTrace := PublicTrace.single (PublicPart.localField (off := 32) multiply.observed
      (checkedSP.trans frame) (by decide) (by decide) (by decide))
    have selTrace := PublicTrace.single (PublicPart.localControl .selectCorrected (by decide) (by decide)
      correctionDone (multiply.sp.trans (checkedSP.trans frame)))
    have selectedStack := stack.trans frame
    have freezeTrace : PublicTrace base original [.field freezeSelection (selectedOffset true)] events :=
      .single (.field observed selectedStack (fun bad => nomatch bad)
        (fun _ => by simpa only [localField, selectedStack] using pointer) (fun bad => nomatch bad))
    refine ⟨out, _, ((checks.append multiply.sail).append select).append path, ?_, ?_, outContext, outPC,
      outSP.trans stack, outOutput.trans (selectedOutput.trans (multiply.output.trans checkedOutput)),
      outSign.trans (selectedSign.trans (multiply.sign.trans checkedSign)), value, ?_⟩
    · simpa only [rootFinishParts, if_pos rfl, List.append_assoc] using
        ((checkTrace.append mulTrace).append selTrace).append freezeTrace
    · simp only [List.length_append, observePolyCode_length]
      have mulCount := multiply.count
      have selectedCount : (selectRoot (selectionSlot true)).length = 1 := by decide +kernel
      omega
    intro p localArea correctionArea nestedArea
    have localOut : ¬(localField selected 96).Contains p := by
      simpa only [localField, stack] using localArea
    have nested : ¬(powerScratch selected).Contains p := by simpa only [powerScratch, stack] using nestedArea
    have mulTarget : ¬(Crypto.X25519.Add.fieldRegion
        (destination (childEntry checked correction) (stageAt correction).call)).Contains p := by
      rw [stage_destination site]
      change ¬(localField checked 160).Contains p
      simpa only [localField, checkedSP] using correctionArea
    have mulNested : ¬(powerScratch checked).Contains p := by
      simpa only [powerScratch, checkedSP] using nestedArea
    exact (keeps p localOut nested).trans ((congrArg (·.cells p) selectedMem).trans
      ((multiply.keeps p mulTarget mulNested).trans (congrArg (·.cells p) checkedMem)))

end Crypto.Ed25519.PointDecode.RISCV64
