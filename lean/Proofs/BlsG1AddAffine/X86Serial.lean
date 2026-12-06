import Proofs.BlsG1AddAffine.X86Transcript
import Proofs.BlsG1AddAffine.X86UsePlan
import Proofs.BlsG1AddAffine.ARMEmitPaths

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 8500000

namespace Crypto.BlsG1AddAffine.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event byteView byteView_read)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Double (pointRegion pointValue readPoint)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFp2Mul (fieldValue read_field_agree)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.ARM64.Imported (read8_of_cell)

private theorem one_kept {base : Val} (c : Invocation base) {s : Cpu} {events : List Event}
    (path : LinkedReplay (family base) c.authority c.cpu events s) :
    fieldValue (byteView s.mem) (oneRegion base).base = montgomeryOne := by
  change (BlsFpNeg.ARM64.readWords (byteView s.mem) (oneRegion base).base).value = 2^384 % modulus
  rw [← c.oneMatches]
  apply congrArg Words.value
  apply read_field_agree _ (slice_valid _ 56 48 c.poolValid (by change _ ≤ 104; decide) (by decide))
  intro p hit
  have noWrite : ¬c.authority.writable p := by
    have pool := slice_inside _ 56 48 c.poolValid (by change _ ≤ 104; decide) (by decide) p hit
    intro allow
    rcases c.scopeAuthority.write p allow with dst | stack
    · exact c.outPool p ⟨dst,pool⟩
    · exact c.stackPool p ⟨stack,pool⟩
  have same := path.keeps_unwritable p noWrite
  simp only [byteView,Arm64.Memory.ofFn,same]

private theorem link_kept {base : Val} (c : Invocation base) {s : Cpu} {events : List Event}
    (path : LinkedReplay (family base) c.authority c.cpu events s) :
    s.mem.readSize .q (linkRegion c.cpu).base = c.cpu.mem.readSize .q (linkRegion c.cpu).base := by
  apply BlsFp12CyclotomicPow.X86_64.read64_agree
  intro j
  apply path.keeps_unwritable
  intro allow
  have hit := Crypto.ARM64.Imported.caller_region_contains_offset _ c.linkValid j.val j.isLt
  rcases c.scopeAuthority.write _ allow with dst | stack
  · exact c.outLink _ ⟨dst,hit⟩
  · exact c.stackLink _ ⟨stack,hit⟩

private theorem saved_stage {base : Val} (c : Invocation base) {s t : Cpu} {plan : List Stage}
    (work : PlanExecution (layout c.cpu) plan (byteView s.mem) (byteView t.mem)) (p : Val)
    (hit : (savedArea c.cpu).Contains p) : t.mem.read p = s.mem.read p := by
  have frame := work.outside (layout_valid c) p (fun h => saved_spill c p ⟨h,hit⟩)
    (fun h => saved_work c p ⟨h,hit⟩)
  exact (byteView_read t.mem p).symm.trans ((read8_of_cell p frame).trans (byteView_read s.mem p))

private theorem double_saved {base : Val} (c : Invocation base) {s t : Cpu}
    (done : DoubleDone c s t) (p : Val) (hit : (savedArea c.cpu).Contains p) :
    t.mem.read p = s.mem.read p := by
  apply done.frame p
  · intro inside
    exact slices_disjoint _ 0 600 1240 48 c.stackValid (by decide)
      (by change _ ≤ 1288; decide) (by decide) (by decide) _ ⟨inside,hit⟩
  · intro inside
    exact c.stackOutput p ⟨saved_inside c p hit,inside⟩

private theorem point_agree {l : Layout} {a b : Arm64.Memory}
    (agree : ∀ i, inputValue l a false i = inputValue l b false i) : readPoint a l.first = readPoint b l.first := by
  have x := agree (0 : Fin 3)
  have y := agree (1 : Fin 3)
  have z := agree (2 : Fin 3)
  change (BlsFpNeg.ARM64.readWords a (l.first+0#64)).value = (BlsFpNeg.ARM64.readWords b (l.first+0#64)).value at x
  rw [BitVec.add_zero] at x
  change (BlsFpNeg.ARM64.readWords a (l.first+48#64)).value = (BlsFpNeg.ARM64.readWords b (l.first+48#64)).value at y
  change (BlsFpNeg.ARM64.readWords a (l.first+96#64)).value = (BlsFpNeg.ARM64.readWords b (l.first+96#64)).value at z
  unfold readPoint
  rw [BlsFp6Mul.ARM64.words_injective _ _ x,BlsFp6Mul.ARM64.words_injective _ _ y,BlsFp6Mul.ARM64.words_injective _ _ z]

theorem body {base : Val} (c : Invocation base) :
    ∃ out trace, LinkedReplay (family base) c.authority c.cpu trace out ∧ BodyTrace c trace ∧ CanReturn c out ∧
      pointValue (byteView out.mem) (layout c.cpu).destination =
        reference (readPoint (byteView c.cpu.mem) (layout c.cpu).first)
          (readAffine (byteView c.cpu.mem) (layout c.cpu).second) := by
  let l := layout c.cpu
  let initial := byteView c.cpu.mem
  let cap := captured c.cpu
  let z := execute Test.infinity.body cap
  obtain ⟨head, pre, _, eqHead, initialReady, initialVisible⟩ := start c
  obtain ⟨test, scanned, afterZero, zeroMem, eqZero⟩ := test_path c .infinity initialReady
  have zResult := initialVisible.first (2 : Fin 3)
  change AtWrapper c z (if inputValue l (byteView cap.mem) false (2 : Fin 3) == 0 then 0x53 else 0x140) at afterZero
  rw [zResult] at afterZero
  have expected := native_reference l initial c.canonicalInput
  have saved (p : Val) : z.mem.read p = (pushedMemory c.cpu 6).read p := by
    rw [zeroMem,show cap.mem = _ from (capture_effect c.cpu c.live).memory]
  have initialRun := pre.append scanned
  by_cases infinity : (inputValue l initial false (2 : Fin 3) == 0) = true
  · rw [if_pos infinity] at afterZero expected
    obtain ⟨out, trace, emitted, traceShape, done⟩ := emit_affine c afterZero (one_kept c initialRun)
    let run  := initialRun.append emitted
    have can : CanReturn c out :=
      ⟨done.pc,done.stack,done.live,done.placed,link_kept c run,fun p held =>
        (done.frame p (fun h => c.stackOutput p ⟨saved_inside c p held,h⟩)).trans (saved p)⟩
    rw [expected,ARM64.affine_coordinates l initial (c.canonicalInput true)]
    have first := initialVisible.second (0 : Fin 2)
    have second := initialVisible.second (1 : Fin 2)
    change fieldValue (byteView cap.mem) (l.second+0#64) = fieldValue initial (l.second+0#64) at first
    rw [BitVec.add_zero] at first
    change fieldValue (byteView cap.mem) (l.second+48#64) = fieldValue initial (l.second+48#64) at second
    have value := done.value_eq
    rw [zeroMem,first,second] at value
    exact ⟨out,_,run,⟨trace,initialReady,.affine infinity afterZero traceShape,by rw [eqHead,eqZero]⟩,can,value⟩
  · rw [if_neg infinity] at afterZero expected
    have initialWork : View l (byteView z.mem) (firstValues c.cpu) (secondValues c.cpu) (fun _ => none) := by
      rw [zeroMem]
      exact initialVisible
    obtain ⟨projected, events, work, project, projWalk, beforeX, visible, written, planned, results⟩ :=
      run_projections c afterZero initialWork
    obtain ⟨xValue,yValue⟩ := PlanValues.projection_slots visible results
    let x := execute Test.x.body projected
    obtain ⟨xTrace, testX, afterX, xMem, eqX⟩ := test_path c .x beforeX
    change AtWrapper c x (if inputValue l (byteView projected.mem) false (0 : Fin 3) ==
      temporaryValue l (byteView projected.mem) 1 then 0x203 else 0x32f) at afterX
    rw [visible.first (0 : Fin 3),xValue] at afterX
    have prefixX := (initialRun.append project).append testX
    have xSaved (p : Val) (held : (savedArea c.cpu).Contains p) :
        x.mem.read p = (pushedMemory c.cpu 6).read p := by rw [xMem,saved_stage c written p held,saved]
    by_cases sameX : (inputValue l initial false (0 : Fin 3) == (projectionValues l initial).1) = true
    · rw [if_pos sameX] at afterX expected
      let y := execute Test.y.body x
      obtain ⟨yTrace, testY, afterY, yMem, eqY⟩ := test_path c .y afterX
      change AtWrapper c y (if inputValue l (byteView x.mem) false (1 : Fin 3) ==
        temporaryValue l (byteView x.mem) 2 then 0x279 else 0x289) at afterY
      rw [xMem,visible.first (1 : Fin 3),yValue] at afterY
      have prefixY := prefixX.append testY
      by_cases sameY : (inputValue l initial false (1 : Fin 3) == (projectionValues l initial).2) = true
      · rw [if_pos sameY] at afterY expected
        have canon i : inputValue l (byteView y.mem) false i < modulus := by
          rw [yMem,xMem,visible.first i]
          exact c.canonicalInput false i
        obtain ⟨entered, callTrace, call, arrival, callMem, seenCall⟩ := enter_double c afterY canon
        obtain ⟨childOut, childTrace, child, effect, nested, childMatches, childShape⟩ := run_double c arrival
        have work := (prefixY.append call).append child
        have jumpCode : checkFragment 0x284 [jump 0x284 0x679] = true := by decide +kernel
        obtain ⟨jumped, placed⟩ := can_jump c (off := 0x284) effect.pc effect.live
          (afterY.ready.placed.after (call.append child) c.codeRights) jumpCode
        have held (p : Val) (hit : (savedArea c.cpu).Contains p) :
            childOut.mem.read p = (pushedMemory c.cpu 6).read p := by
          rw [double_saved c effect p hit,nonspill_mem_read c callMem p
            (fun h => saved_spill c p ⟨h,hit⟩),yMem]
          exact xSaved p hit
        have same : readPoint (byteView entered.mem) l.first = readPoint initial l.first := by
          apply point_agree
          intro i
          have equal := read_field_agree _ (inputSlot_valid (layout_valid c) false i) (fun p hit =>
            enter_frame c callMem p (fun h => c.stackSource false p
              ⟨spill_inside c p h,inputSlot_inside (layout_valid c) false i p hit⟩))
          have eq : inputValue l (byteView entered.mem) false i = inputValue l (byteView y.mem) false i :=
            congrArg Words.value equal
          rw [eq,yMem,xMem]
          exact visible.first i
        rw [expected]
        refine ⟨_,_,work.append jumped,?_,⟨rfl,effect.stack,effect.live,placed,link_kept c (work.append jumped),held⟩,
          effect.value.trans (congrArg BlsG1Double.reference same)⟩
        have doubleShape : DoubleTrace c y ((callTrace ++ childTrace) ++ wrapperEvents [jump 0x284 0x679] childOut) :=
          ⟨callTrace,childTrace,entered,childOut,nested,seenCall,arrival,effect,childMatches,childShape,rfl⟩
        refine ⟨_,initialReady,.finite (Bool.eq_false_iff.mpr infinity) projWalk beforeX
          (.doubles sameX sameY afterX afterY doubleShape),?_⟩
        rw [eqHead,eqZero,eqX,eqY]
        simp only [List.append_assoc,x]
      · rw [if_neg sameY] at afterY expected
        obtain ⟨out, trace, emitted, traceShape, done⟩ := emit_inverse c afterY (one_kept c prefixY)
        let run := prefixY.append emitted
        rw [expected,ARM64.infinity_coordinates]
        refine ⟨out,_,run,?_,⟨done.pc,done.stack,done.live,done.placed,link_kept c run,fun p held =>
          (done.frame p (fun h => c.stackOutput p ⟨saved_inside c p held,h⟩)).trans (by rw [yMem]; exact xSaved p held)⟩,
          done.value_eq⟩
        refine ⟨_,initialReady,.finite (Bool.eq_false_iff.mpr infinity) projWalk beforeX
          (.inverse sameX (Bool.eq_false_iff.mpr sameY) afterX afterY traceShape),?_⟩
        rw [eqHead,eqZero,eqX,eqY]
        simp only [List.append_assoc,x]
    · rw [if_neg sameX] at afterX expected
      have workView : View l (byteView x.mem) (firstValues c.cpu) (secondValues c.cpu) work := by
        rw [xMem]
        exact visible
      obtain ⟨calcOut, calcTrace, arithmetic, workWalk, atEnd, effect, answer⟩ := run_generic c afterX workView planned
      obtain ⟨emit,done⟩ := copy_result_path c ⟨atEnd.ready.pc,atEnd.ready.pointers.workspace,
        atEnd.ready.pointers.destination,atEnd.ready.live,atEnd.ready.placed⟩
      let run := (prefixX.append arithmetic).append emit
      rw [expected]
      refine ⟨_,_,run,?_,⟨done.pc,done.stack.trans atEnd.ready.pointers.workspace,done.live,
        atEnd.ready.placed.after emit c.codeRights,link_kept c run,
        fun p held => (done.frame p (fun h => c.stackOutput p ⟨saved_inside c p held,h⟩)).trans
          ((saved_stage c effect p held).trans (xSaved p held))⟩,done.point.trans answer⟩
      refine ⟨_,initialReady,.finite (Bool.eq_false_iff.mpr infinity) projWalk beforeX
        (.generic (Bool.eq_false_iff.mpr sameX) workWalk atEnd done),?_⟩
      rw [eqHead,eqZero,eqX]
      simp only [List.append_assoc]

structure SerialResult {base : Val} (c : Invocation base) (before out : Cpu) : Prop where
  value : pointValue (byteView out.mem) (layout c.cpu).destination =
    reference (readPoint (byteView c.cpu.mem) (layout c.cpu).first)
      (readAffine (byteView c.cpu.mem) (layout c.cpu).second)
  caller : Returned c.cpu before out

theorem serial {base : Val} (c : Invocation base) :
    ∃ before out trace, LinkedReplay (family base) c.authority c.cpu trace out ∧ Transcript c trace ∧ SerialResult c before out := by
  obtain ⟨before,head,ran,segments,ready,value⟩ := body c
  obtain ⟨tail,returned⟩ := finish c ready
  exact ⟨before,_,_,ran.append tail,⟨before,head,segments,ready,rfl⟩,⟨by rw [returned.memory]; exact value,returned⟩⟩

end Crypto.BlsG1AddAffine.X86_64
