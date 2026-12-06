import Proofs.BlsG1AddAffine.ARMTranscript

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6500000

namespace Crypto.BlsG1AddAffine.ARM64

open Arm64 (State Memory)
open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsG1Double (pointRegion pointValue readPoint)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Mul (fieldValue read_field_agree)
open Crypto.HMACSHA256.ARM64 (frameMem)

private theorem one_after_capture {base : Word} (c : Invocation base) :
    fieldValue (captured c.cpu).mem (onePool base).base = montgomeryOne := by
  change (readWords (captured c.cpu).mem (onePool base).base).value = 2^384 % modulus
  rw [← c.oneMatches]
  apply congrArg Words.value
  apply read_field_agree _ c.oneValid
  intro p hit
  exact capture_outside c p (fun h => c.stackOne p ⟨saved_inside c p h,hit⟩)

private theorem one_after_plan {base : Word} (c : Invocation base) {a b : Memory} {plan : List Stage}
    (worked : PlanExecution (layout c.cpu) plan a b) :
    fieldValue b (onePool base).base = fieldValue a (onePool base).base := by
  apply congrArg Words.value
  apply read_field_agree _ c.oneValid
  intro p hit
  exact worked.outside (layout_valid c) p (fun inside => c.stackOne p ⟨spill_inside c p inside, hit⟩)
    (fun inside => c.stackOne p ⟨work_inside c p inside,hit⟩)

private theorem point_agreement {l : Layout} {a b : Memory}
    (agree : ∀ i, inputValue l a false i = inputValue l b false i) :
    readPoint a l.first = readPoint b l.first := by
  have x := agree (0 : Fin 3)
  have y := agree (1 : Fin 3)
  have z := agree (2 : Fin 3)
  change (readWords a (l.first+0#64)).value = (readWords b (l.first+0#64)).value at x
  rw [BitVec.add_zero] at x
  change (readWords a (l.first+48#64)).value = (readWords b (l.first+48#64)).value at y
  change (readWords a (l.first+96#64)).value = (readWords b (l.first+96#64)).value at z
  unfold readPoint
  rw [BlsFp6Mul.ARM64.words_injective _ _ x, BlsFp6Mul.ARM64.words_injective _ _ y,
    BlsFp6Mul.ARM64.words_injective _ _ z]

theorem body {base : Word} (c : Invocation base) :
    ∃ out events, LinkedExecution base c.cpu events out ∧ BodyTrace base c.cpu out events ∧ CanReturn c out ∧
      pointValue out.mem (layout c.cpu).destination =
        reference (readPoint c.cpu.mem (layout c.cpu).first) (readAffine c.cpu.mem (layout c.cpu).second) ∧
      ∀ p, ¬(stackRegion c.cpu).Contains p → ¬(pointRegion (layout c.cpu).destination).Contains p →
        out.mem.cells p = c.cpu.mem.cells p := by
  let l := layout c.cpu
  let cap := captured c.cpu
  let checked := zeroChecked cap
  obtain ⟨enter, enterReplay, enterPath, ready⟩ := capture_run c
  obtain ⟨zeroTrace, zeroReplay, zeroPath, atZero, zeroMem⟩ := zero_path c ready
  have capView := captures_view c
  have capSaved (p : Word) : (checked.mem.cells p) = (frameMem c.cpu 96#64).cells p := by
    rw [zeroMem, (capture_spec c).memory]
  have capOne : fieldValue checked.mem (onePool base).base = montgomeryOne := by
    rw [zeroMem]
    exact one_after_capture c
  have capFrame (p : Word) (outside : ¬(stackRegion c.cpu).Contains p) :
      checked.mem.cells p = c.cpu.mem.cells p :=
    (congrArg (fun m : Memory => m.cells p) zeroMem).trans
      (capture_outside c p (fun h => outside (saved_inside c p h)))
  have zAtEntry : inputValue l cap.mem false (2 : Fin 3) = inputValue l c.cpu.mem false (2 : Fin 3) :=
    capView.first (2 : Fin 3)
  rw [zAtEntry] at atZero
  have expected := native_reference l c.cpu.mem c.canonical
  by_cases infinity : (inputValue l c.cpu.mem false (2 : Fin 3) == 0) = true
  · rw [if_pos infinity] at atZero expected
    obtain ⟨last, emitReplay, emitPath, result⟩ := emit_affine c atZero (fun p _ => capSaved p) capOne
    rw [expected, affine_coordinates _ _ (c.canonical true)]
    have x := capView.second (0 : Fin 2)
    have y := capView.second (1 : Fin 2)
    change fieldValue cap.mem (l.second+0#64) = fieldValue c.cpu.mem (l.second+0#64) at x
    rw [BitVec.add_zero] at x
    change fieldValue cap.mem (l.second+48#64) = fieldValue c.cpu.mem (l.second+48#64) at y
    have value := result.value_eq
    rw [zeroMem,x,y] at value
    exact ⟨_,_,(enterPath.append zeroPath).append emitPath,
      ⟨cap,checked,enter,zeroTrace,last,enterReplay,ready,zeroReplay,
        .affine infinity atZero emitReplay,rfl⟩,result.ready,value,fun p stack out => (result.outside p out).trans (capFrame p stack)⟩
  · rw [if_neg infinity] at atZero expected
    have checkedView : View l checked.mem (firstValues c.cpu) (secondValues c.cpu) (fun _ => none) := by
      rw [zeroMem]
      exact capView
    obtain ⟨proj, projTrace, work, projPath, projReplay, atCompare, visible, projWork, projectedPlan, projection⟩ :=
      run_projections c atZero checkedView
    obtain ⟨xSlot,ySlot⟩ := projection_slots visible projection
    have projSaved (p : Word) (hit : (savedRegion c.cpu).Contains p) :
        proj.mem.cells p = (frameMem c.cpu 96#64).cells p :=
      (stages_keep_saved c projWork p hit).trans (capSaved p)
    have projOne : fieldValue proj.mem (onePool base).base = montgomeryOne :=
      (one_after_plan c projWork).trans capOne
    have projFrame (p : Word) (outside : ¬(stackRegion c.cpu).Contains p) :
        proj.mem.cells p = c.cpu.mem.cells p :=
      (projWork.outside (layout_valid c) p (fun h => outside (spill_inside c p h))
        (fun h => outside (work_inside c p h))).trans (capFrame p outside)
    let comparedX := coordinateChecked false proj
    obtain ⟨xTrace, xReplay, xPath, afterX, xMem⟩ := comparison_path c false atCompare
    have xTest := visible.first (0 : Fin 3)
    change AtWrapper base c.cpu comparedX
      (if inputValue l proj.mem false (0 : Fin 3) == temporaryValue l proj.mem 1 then 348 else 548) at afterX
    rw [xTest,xSlot] at afterX
    let beforeX := ((enterPath.append zeroPath).append projPath).append xPath
    by_cases sameX : (inputValue l c.cpu.mem false (0 : Fin 3) == (projectionValues l c.cpu.mem).1) = true
    · rw [if_pos sameX] at afterX expected
      let comparedY := coordinateChecked true comparedX
      obtain ⟨yTrace, yReplay, yPath, afterY, yMem⟩ := comparison_path c true afterX
      have yTest := visible.first (1 : Fin 3)
      change AtWrapper base c.cpu comparedY
        (if inputValue l comparedX.mem false (1 : Fin 3) == temporaryValue l comparedX.mem 2 then 440 else 456) at afterY
      rw [xMem,yTest,ySlot] at afterY
      by_cases sameY : (inputValue l c.cpu.mem false (1 : Fin 3) == (projectionValues l c.cpu.mem).2) = true
      · rw [if_pos sameY] at afterY expected
        have canonical : ∀ i, inputValue l comparedY.mem false i < modulus := by
          intro i
          rw [yMem,xMem,visible.first i]
          exact c.canonical false i
        obtain ⟨out, trace, emits, doubled, ret, value, frame⟩ :=
          emit_double c afterY canonical (fun p hit => by rw [yMem,xMem]; exact projSaved p hit)
        rw [expected]
        refine ⟨out,(enter ++ zeroTrace) ++ (projTrace ++ xTrace ++ (yTrace ++ trace)),?_,?_,ret,value.trans
          (congrArg BlsG1Double.reference (by
            rw [yMem,xMem]
            exact point_agreement visible.first)),?_⟩
        · simpa only [List.append_assoc] using (beforeX.append yPath).append emits
        · exact ⟨cap,checked,enter,zeroTrace,_,enterReplay,ready,zeroReplay,
            .finite (Bool.eq_false_iff.mpr infinity) atZero projReplay atCompare xReplay
              (.doubles sameX sameY afterX yReplay afterY doubled),rfl⟩
        · intro p stack output
          apply (frame p stack output).trans
          rw [yMem,xMem]
          exact projFrame p stack
      · rw [if_neg sameY] at afterY expected
        obtain ⟨last, emitReplay, emitPath, result⟩ := emit_inverse c afterY
          (fun p hit => by rw [yMem,xMem]; exact projSaved p hit)
          (by rw [yMem,xMem]; exact projOne)
        rw [expected, infinity_coordinates]
        refine ⟨_,(enter ++ zeroTrace) ++ (projTrace ++ xTrace ++ (yTrace ++ last)),?_,?_,result.ready,result.value_eq,?_⟩
        · simpa only [List.append_assoc] using (beforeX.append yPath).append emitPath
        · exact ⟨cap,checked,enter,zeroTrace,_,enterReplay,ready,zeroReplay,
            .finite (Bool.eq_false_iff.mpr infinity) atZero projReplay atCompare xReplay
              (.inverse sameX (Bool.eq_false_iff.mpr sameY) afterX yReplay afterY emitReplay),rfl⟩
        · intro p stack output
          exact (result.outside p output).trans (by rw [yMem,xMem]; exact projFrame p stack)
    · rw [if_neg sameX] at afterX expected
      have next : View l comparedX.mem (firstValues c.cpu) (secondValues c.cpu) work := by rw [xMem]; exact visible
      obtain ⟨calculated, middle, ran, arithmetic, atGeneric, writes, effect⟩ := run_generic c afterX next projectedPlan
      obtain ⟨last, emitReplay, emitPath, result⟩ := emit_generic c atGeneric
        (fun p hit => (stages_keep_saved c writes p hit).trans (by rw [xMem]; exact projSaved p hit))
      rw [expected]
      refine ⟨_,(enter ++ zeroTrace) ++ (projTrace ++ xTrace ++ (middle ++ last)),?_,?_,
        result.ready,result.value_eq.trans effect,?_⟩
      · simpa only [List.append_assoc] using (beforeX.append ran).append emitPath
      · exact ⟨cap,checked,enter,zeroTrace,_,enterReplay,ready,zeroReplay,
          .finite (Bool.eq_false_iff.mpr infinity) atZero projReplay atCompare xReplay
            (.generic (Bool.eq_false_iff.mpr sameX) afterX arithmetic atGeneric emitReplay),rfl⟩
      · intro p stack output
        exact (result.outside p output).trans ((writes.outside (layout_valid c) p
          (fun h => stack (spill_inside c p h)) (fun h => stack (work_inside c p h))).trans
          (by rw [xMem]; exact projFrame p stack))

structure SerialResult {base : Word} (c : Invocation base) (out : State) : Prop where
  value : pointValue out.mem (layout c.cpu).destination =
    reference (readPoint c.cpu.mem (layout c.cpu).first) (readAffine c.cpu.mem (layout c.cpu).second)
  caller : BlsG1Double.ARM64.ReturnFacts c.cpu out
  status : out.readReg64 .x0 = 0#64
  frame : ∀ p, ¬(stackRegion c.cpu).Contains p → ¬(pointRegion (layout c.cpu).destination).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

theorem serial {base : Word} (c : Invocation base) :
    ∃ out events, LinkedExecution base c.cpu events out ∧ Transcript c out events ∧ SerialResult c out := by
  obtain ⟨before, path, bodyRun, shape, ready, value, frame⟩ := body c
  obtain ⟨events, finishReplay, tail⟩ := finish_path c ready
  obtain ⟨caller, mem, status⟩ := finish_result c ready
  exact ⟨finished before, path ++ events, bodyRun.append tail, ⟨before,path,events,shape,ready,finishReplay,rfl⟩, ⟨by rw [mem]; exact value,caller,status,fun p stack out => by rw [mem]; exact frame p stack out⟩⟩

end Crypto.BlsG1AddAffine.ARM64
