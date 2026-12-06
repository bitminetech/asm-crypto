import Proofs.BlsG1AddAffine.RISCVTranscript
import Proofs.BlsG1AddAffine.RISCVUsePlan
import Proofs.BlsG1AddAffine.RISCVDecisions
import Proofs.BlsG1AddAffine.ARMEmitPaths
import Proofs.BlsFp6Mul.ARMAddSub

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 8500000

namespace Crypto.BlsG1AddAffine.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsG1Double (pointRegion pointValue readPoint)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFp2Mul (fieldValue read_field_agree)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

private theorem one_kept {base : Addr} (c : Invocation base) {s : CPU} {events : List (List Access)}
    (path : Path c.cpu c.cpu events s) :
    fieldValue s.mem (oneRegion c.cpu).base = montgomeryOne := by
  change (BlsFpNeg.ARM64.readWords s.mem (oneRegion c.cpu).base).value = 2^384 % modulus
  rw [← c.oneMatches]
  apply congrArg Words.value
  apply read_field_agree _ c.oneValid
  intro p hit
  apply (path.frame c.permissions).2
  intro writes
  rcases writes with dst | stack
  · exact c.outOne p ⟨dst,hit⟩
  · exact c.stackOne p ⟨stack,hit⟩

private theorem saved_stage {base : Addr} (c : Invocation base) {s t : CPU} {plan : List Stage}
    (work : PlanExecution (layout c.cpu) plan s.mem t.mem) (p : Addr)
    (hit : (savedArea c.cpu).Contains p) : t.mem.cells p = s.mem.cells p :=
  work.outside (layout_valid c) p (fun h => saved_away_spill c p ⟨hit,h⟩)
    (fun h => saved_away_work c p ⟨hit,h⟩)

private theorem double_saved {base : Addr} (c : Invocation base) {s t : CPU}
    (done : DoubleDone c s t) (p : Addr) (hit : (savedArea c.cpu).Contains p) :
    t.mem.cells p = s.mem.cells p := by
  apply done.frame p
  · intro inside
    exact slices_disjoint _ 0 672 1296 112 c.stackValid (by decide)
      (by change _ ≤ 1408; decide) (by decide) (by decide) _ ⟨inside,hit⟩
  · intro inside
    exact c.stackOutput p ⟨saved_inside c p hit,inside⟩

structure CanReturn {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  pc : s.pc = c.cpu.pc+0x270#64
  stack : s.reg 2#5 = (layout c.cpu).work
  placed : Placed c.cpu s
  saved : ∀ p, (savedArea c.cpu).Contains p → s.mem.cells p = (savedMemory c.cpu).cells p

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

theorem body {base : Addr} (c : Invocation base) :
    ∃ out trace, Path c.cpu c.cpu trace out ∧ BodyTrace c trace ∧ CanReturn c out ∧
      pointValue out.mem (layout c.cpu).destination =
        reference (readPoint c.cpu.mem (layout c.cpu).first)
          (readAffine c.cpu.mem (layout c.cpu).second) := by
  let l := layout c.cpu
  let initial := c.cpu.mem
  let cap := captured c.cpu
  let z := Test.infinity.after cap
  obtain ⟨pre, initialReady, initialVisible⟩ := capture_path c
  obtain ⟨test, scanned, afterZero, zeroMem, eqZero⟩ := test_path c .infinity initialReady
  have zResult := initialVisible.first (2 : Fin 3)
  change AtWrapper c.cpu z (if inputValue l cap.mem false (2 : Fin 3) == 0 then 0x5a else 0x98) at afterZero
  rw [zResult] at afterZero
  have expected := native_reference l initial c.canonical
  have saved (p : Addr) : z.mem.cells p = (savedMemory c.cpu).cells p := by
    rw [zeroMem,capture_memory]
  have initialRun := pre.append scanned
  by_cases infinity : (inputValue l initial false (2 : Fin 3) == 0) = true
  · rw [if_pos infinity] at afterZero expected
    obtain ⟨out, trace, emitted, traceShape, done⟩ := emit_affine c afterZero (fun a h => initialRun.keeps_grant a h) (one_kept c initialRun)
    let run  := initialRun.append emitted
    have can : CanReturn c out :=
      ⟨done.pc,done.stack,done.placed,fun p held =>
        (done.frame p (fun h => c.stackOutput p ⟨saved_inside c p held,h⟩)).trans (saved p)⟩
    rw [expected,ARM64.affine_coordinates l initial (c.canonical true)]
    have first := initialVisible.second (0 : Fin 2)
    have second := initialVisible.second (1 : Fin 2)
    change fieldValue cap.mem (l.second+0#64) = fieldValue initial (l.second+0#64) at first
    rw [BitVec.add_zero] at first
    change fieldValue cap.mem (l.second+48#64) = fieldValue initial (l.second+48#64) at second
    have value := done.value_eq
    rw [zeroMem,first,second] at value
    exact ⟨out,_,run,⟨trace,initialReady,.affine infinity afterZero traceShape,by rw [eqZero]⟩,can,value⟩
  · rw [if_neg infinity] at afterZero expected
    have initialWork : View l z.mem (firstValues c.cpu) (secondValues c.cpu) (fun _ => none) := by
      rw [zeroMem]
      exact initialVisible
    obtain ⟨projected, events, work, project, projWalk, beforeX, visible, written, planned, results⟩ :=
      run_projections c afterZero initialWork
    obtain ⟨xValue,yValue⟩ := PlanValues.projection_slots visible results
    let x := Test.x.after projected
    obtain ⟨xTrace, testX, afterX, xMem, eqX⟩ := test_path c .x beforeX
    change AtWrapper c.cpu x (if inputValue l projected.mem false (0 : Fin 3) ==
      temporaryValue l projected.mem 1 then 0xf0 else 0x17e) at afterX
    rw [visible.first (0 : Fin 3),xValue] at afterX
    have prefixX := (initialRun.append project).append testX
    have xSaved (p : Addr) (held : (savedArea c.cpu).Contains p) :
        x.mem.cells p = (savedMemory c.cpu).cells p := by rw [xMem,saved_stage c written p held,saved]
    by_cases sameX : (inputValue l initial false (0 : Fin 3) == (projectionValues l initial).1) = true
    · rw [if_pos sameX] at afterX expected
      let y := Test.y.after x
      obtain ⟨yTrace, testY, afterY, yMem, eqY⟩ := test_path c .y afterX
      change AtWrapper c.cpu y (if inputValue l x.mem false (1 : Fin 3) ==
        temporaryValue l x.mem 2 then 0x11a else 0x124) at afterY
      rw [xMem,visible.first (1 : Fin 3),yValue] at afterY
      have prefixY := prefixX.append testY
      by_cases sameY : (inputValue l initial false (1 : Fin 3) == (projectionValues l initial).2) = true
      · rw [if_pos sameY] at afterY expected
        have canon i : inputValue l y.mem false i < modulus := by
          rw [yMem,xMem,visible.first i]
          exact c.canonical false i
        obtain ⟨call, arrival, callMem⟩ := enter_double c afterY (fun a h => prefixY.keeps_grant a h) canon
        obtain ⟨childOut, childTrace, child, effect, nested, restricted, childMatches, childShape⟩ := run_double c arrival
        have work := (prefixY.append call).append child
        have jumped := jump_path (work.keeps_placed c.placed) (site := 0x122) effect.pc jump_sites.2.1
        have held (p : Addr) (hit : (savedArea c.cpu).Contains p) :
            childOut.mem.cells p = (savedMemory c.cpu).cells p := by
          rw [double_saved c effect p hit,callMem,yMem]
          exact xSaved p hit
        have same : readPoint (Crypto.Poly1305.RISCV64.execute doubleCode y).mem l.first = readPoint initial l.first := by
          rw [callMem,yMem,xMem]
          exact point_agree visible.first
        rw [expected]
        refine ⟨_,_,work.append jumped,?_,⟨rfl,effect.stack,(work.append jumped).keeps_placed c.placed,held⟩,
          effect.value.trans (congrArg BlsG1Double.reference same)⟩
        have doubleShape : DoubleTrace c y _ :=
          ⟨childTrace,childOut,restricted,nested,arrival,effect,childMatches,childShape,rfl⟩
        refine ⟨_,initialReady,.finite (Bool.eq_false_iff.mpr infinity) projWalk beforeX
          (.doubles sameX sameY afterX afterY doubleShape),?_⟩
        rw [eqZero,eqX,eqY]
        simp only [List.append_assoc,x]
      · rw [if_neg sameY] at afterY expected
        obtain ⟨out, trace, emitted, traceShape, done⟩ := emit_inverse c afterY (fun a h => prefixY.keeps_grant a h) (one_kept c prefixY)
        let run := prefixY.append emitted
        rw [expected,ARM64.infinity_coordinates]
        refine ⟨out,_,run,?_,⟨done.pc,done.stack,done.placed,fun p held =>
          (done.frame p (fun h => c.stackOutput p ⟨saved_inside c p held,h⟩)).trans (by rw [yMem]; exact xSaved p held)⟩,
          done.value_eq⟩
        refine ⟨_,initialReady,.finite (Bool.eq_false_iff.mpr infinity) projWalk beforeX
          (.inverse sameX (Bool.eq_false_iff.mpr sameY) afterX afterY traceShape),?_⟩
        rw [eqZero,eqX,eqY]
        simp only [List.append_assoc,x]
    · rw [if_neg sameX] at afterX expected
      have workView : View l x.mem (firstValues c.cpu) (secondValues c.cpu) work := by
        rw [xMem]
        exact visible
      obtain ⟨calcOut, calcTrace, arithmetic, workWalk, atEnd, effect, answer⟩ := run_generic c afterX workView planned
      have prior := prefixX.append arithmetic
      obtain ⟨emit,done⟩ := copy_result_path c ⟨atEnd.pc,atEnd.stack,atEnd.output,atEnd.placed,
        fun a h => prior.keeps_grant a h⟩
      let run := prior.append emit
      rw [expected]
      refine ⟨_,_,run,?_,⟨done.pc,done.stack,run.keeps_placed c.placed,
        fun p held => (done.frame p (fun h => c.stackOutput p ⟨saved_inside c p held,h⟩)).trans
          ((saved_stage c effect p held).trans (xSaved p held))⟩,done.value.trans answer⟩
      refine ⟨_,initialReady,.finite (Bool.eq_false_iff.mpr infinity) projWalk beforeX
        (.generic (Bool.eq_false_iff.mpr sameX) workWalk atEnd done),?_⟩
      rw [eqZero,eqX]
      simp only [List.append_assoc]

structure SerialResult {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  value : pointValue out.mem (layout c.cpu).destination =
    reference (readPoint c.cpu.mem (layout c.cpu).first) (readAffine c.cpu.mem (layout c.cpu).second)
  caller : BlsG1Double.RISCV64.ReturnFacts c.cpu out
  status : out.reg 10#5 = 0#64

theorem serial {base : Addr} (c : Invocation base) :
    ∃ out trace, Path c.cpu c.cpu trace out ∧ Transcript c trace ∧ SerialResult c out := by
  obtain ⟨before,head,ran,segments,ready,value⟩ := body c
  have tail := release_path c ready.placed ready.pc ready.stack (fun a h => ran.keeps_grant a h)
  obtain ⟨abi,mem⟩ := release_abi c ready.stack ready.saved
  exact ⟨_,_,ran.append tail,⟨before,head,segments,ready.pc,ready.stack,rfl⟩,⟨by rw [mem]; exact value,abi,release_status before⟩⟩

end Crypto.BlsG1AddAffine.RISCV64
