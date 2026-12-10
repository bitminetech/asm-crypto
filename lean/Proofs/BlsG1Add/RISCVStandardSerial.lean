import Proofs.BlsG1Add.RISCVStandardResultCopy
import Proofs.BlsG1Add.RISCVStandardPlatform

set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1Add.Standard.RISCV64

open Crypto.BlsG1Add
open Crypto.BlsG1Add.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.AES128CTR.RISCV64 (observations)
open Crypto.BlsG1Double (pointValue pointRegion)
open Crypto.BlsFp12Conjugate (slice slices_disjoint)

structure Transcript {base : Addr} (c : Invocation base) (t : CPU) (events : List (List Access)) : Prop where
  parts : ∃ (arrival after : CPU) (pre : List (List Access)),
    Front c arrival ∧ FrontTranscript c arrival pre ∧
    Ready c arrival (readyLoop arrival) ∧ SelectorResult c arrival after ∧
    after = selectorOut arrival ∧ ResultCopyReady c after ∧ ResultCopyDone c after (resultCopied after) ∧
    t = returned (resultCopied after) ∧ events = pre ++ selectTrace arrival ++ resultCopyTrace after ++
      observations (aesOps release) (resultCopied after)

structure SerialResult {base : Addr} (c : Invocation base) (t : CPU) : Prop where
  value : pointValue t.mem (layout c.cpu).destination = reference (firstPoint c.cpu) (secondPoint c.cpu)
  caller : BlsG1Double.RISCV64.ReturnFacts c.cpu t
  status : t.reg 10#5 = 0#64
  frame : ∀ p, ¬(stackRegion c.cpu).Contains p → ¬(pointRegion (layout c.cpu).destination).Contains p →
    t.mem.cells p = c.cpu.mem.cells p

private theorem work_point_slice (l : Layout) : slice (workRegion l) 0 144 = pointRegion l.work := by
  simp [slice,workRegion,pointRegion]

private theorem work_point_inside {base : Addr} (c : Invocation base) (p : Addr)
    (hit : (pointRegion (layout c.cpu).work).Contains p) : (stackRegion c.cpu).Contains p :=
  work_inside c p (BlsFp12Conjugate.slice_inside _ 0 144 (layout_valid c).work
    (by change 144 ≤ 720; decide) (by decide) p ((work_point_slice _).symm ▸ hit))

private theorem epilogue {base : Addr} (c : Invocation base) {s t : CPU}
    (front : Front c s) (result : SelectorResult c s t) (copied : ResultCopyDone c t (resultCopied t)) :
    ∀ p, (savedArea c.cpu).Contains p → (resultCopied t).mem.cells p = (savedMemory c.cpu).cells p := by
  intro p h
  have apart : ¬(pointRegion (layout c.cpu).destination).Contains p :=
    fun d => c.stackOutput p ⟨saved_inside c p h,d⟩
  have work : ¬(pointRegion (layout c.cpu).work).Contains p := by
    intro w
    have fits : (slice (workRegion (layout c.cpu)) 0 144).Contains p := (work_point_slice _).symm ▸ w
    exact saved_away_work c p ⟨h,BlsFp12Conjugate.slice_inside _ _ _ (layout_valid c).work
      (by change 144 ≤ 720; decide) (by decide) p fits⟩
  have separate : ¬ (pointRegion ((layout c.cpu).work+576#64)).Contains p :=
    fun hit => saved_away_work c p ⟨h,BlsFp12Conjugate.slice_inside _ 576 144 (layout_valid c).work
      (by change _ ≤ 720; decide) (by decide) p hit⟩
  exact (copied.frame p apart).trans ((result.frame p separate work).trans (front.saved p h))

private theorem finish_serial {base : Addr} (c : Invocation base) {s t : CPU} {pre mid : List (List Access)}
    (fn : Front c s) (transcript : FrontTranscript c s pre)
    (known : Ready c s (readyLoop s)) (value : SelectorResult c s t)
    (model : t = selectorOut s) (events : mid = selectTrace s)
    (native : Path c.cpu c.cpu pre s) (selected : Path c.cpu s mid t) :
    ∃ out trace, Path c.cpu c.cpu trace out ∧ Transcript c out trace ∧ SerialResult c out := by
  have setup := native.append selected
  have copyReady : ResultCopyReady c t := ⟨value.pc,value.stack,value.output,setup.keeps_placed c.placed,
    fun a h => setup.keeps_grant a h⟩
  obtain ⟨copy,copied⟩ := copy_result_path c copyReady
  have before := setup.append copy
  have finish := release_path c (before.keeps_placed c.placed) copied.pc copied.stack
    (fun a h => before.keeps_grant a h)
  have abi := release_abi c copied.stack (epilogue c fn value copied)
  have answer := selector_value c fn known value
  refine ⟨returned (resultCopied t),_,before.append finish,
    ⟨s,t,pre,fn,transcript,known,value,model,copyReady,copied,rfl,by rw [events]⟩,
    ⟨?_,abi.1,release_status _,?_⟩⟩
  · rw [abi.2,copied.value]
    exact answer
  · intro p stack result
    rw [abi.2,copied.frame p result]
    exact (value.frame p (fun hit => stack (work_contains c 576 (by decide) p hit))
      (fun hit => stack (work_point_inside c p hit))).trans (fn.exterior p stack)

theorem serial {base : Addr} (c : Invocation base) :
    ∃ out trace, Path c.cpu c.cpu trace out ∧ Transcript c out trace ∧ SerialResult c out := by
  obtain ⟨s,pre,native,front,transcript⟩ := run_front c
  obtain ⟨walk,ready,selected⟩ := selector c front
  exact finish_serial c front transcript ready selected rfl rfl native walk

end Crypto.BlsG1Add.Standard.RISCV64
