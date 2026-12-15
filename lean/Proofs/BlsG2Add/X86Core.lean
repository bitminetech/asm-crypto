import Proofs.BlsG2Add.X86Predicates
import Proofs.BlsG2Add.X86Start
import Proofs.BlsG2Add.Output

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 7500000

namespace Crypto.BlsG2Add.X86_64

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event byteView)
open Crypto.BlsG2Double (pointRegion pointValue readPoint decode coordinates)
open Crypto.BlsFp6Mul (reduced fromFp2)

def input (s : Cpu) (side : Bool) := inputValue (layout s) (byteView s.mem) side

def initialPoint (s : Cpu) (side : Bool) := readPoint (byteView s.mem) (source (layout s) side)

def firstZero (s : Cpu) := pairZero (input s false 2)

def secondZero (s : Cpu) := pairZero (input s true 2)

def projectionX (s : Cpu) : Bool :=
  let p := project (decode (initialPoint s false)) (decode (initialPoint s true))
  pairEqual (fromFp2 p.u1) (fromFp2 p.u2)

def projectionY (s : Cpu) : Bool :=
  let p := project (decode (initialPoint s false)) (decode (initialPoint s true))
  pairEqual (fromFp2 p.s1) (fromFp2 p.s2)

def genericPoint (s : Cpu) := coordinates (polynomial (decode (initialPoint s false)) (decode (initialPoint s true)))

structure CoreRoute {base : Val} (c : Invocation base) (out : Cpu) (events : List Event) : Prop where
  path : ∃ middle, ∃ projectionEvents genericEvents,
    StagesWalk c projectionSites (captured c.cpu) projectionEvents middle ∧
    AtWrapper c middle 200 ∧
    StagesWalk c genericSites (yCompared (xCompared middle)) genericEvents out ∧
    events = (((wrapperEvents capture c.cpu ++ projectionEvents) ++ selectorEvents (compareCode 192 288 .r14) middle) ++
      selectorEvents (compareCode 384 480 .r15) (xCompared middle)) ++ genericEvents

structure CoreOutput {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  ready : AtWrapper c out 1248
  generic : pointValue (byteView out.mem) (genericBase (layout c.cpu)) = genericPoint c.cpu
  xMask : out.regs.get .r14 = mask (projectionX c.cpu)
  yMask : out.regs.get .r15 = mask (projectionY c.cpu)
  saved : ∀ p, (savedArea c.cpu).Contains p → out.mem.read p = (Crypto.HMACSHA256.X86_64.pushedMemory c.cpu 6).read p
  outside : ∀ p, ¬(stackRegion c.cpu).Contains p → (byteView out.mem).cells p = (byteView c.cpu.mem).cells p
  inputs : ∀ side i, inputValue (layout c.cpu) (byteView out.mem) side i = input c.cpu side i

private theorem member_projection (p : Stage × Nat) (h : p ∈ projectionSites) : p ∈ sites :=
  List.mem_of_mem_take h

private theorem member_generic (p : Stage × Nat) (h : p ∈ genericSites) : p ∈ sites :=
  List.mem_of_mem_drop h

private theorem keep_saved {base : Val} (c : Invocation base) (p : Val) (hit : (savedArea c.cpu).Contains p)
    {stages : List Stage} {s t : Cpu}
    (plan : PlanExecution (layout c.cpu) stages (byteView s.mem) (byteView t.mem)) :
    t.mem.read p = s.mem.read p := by
  have same := plan.outside (layout_valid c) p (fun h => saved_spill c p ⟨h,hit⟩)
    (fun h => saved_work c p ⟨h,hit⟩)
  exact Crypto.BlsFp6Mul.X86_64.byte_from_cells same

theorem native_core {base : Val} (c : Invocation base) :
    ∃ out events, Path c.cpu c.authority c.cpu events out ∧ CoreRoute c out events ∧ CoreOutput c out := by
  obtain ⟨mid,final,firstPlan,projectValues,secondPlan,resultValues⟩ :=
    native_plan (layout c.cpu) (byteView c.cpu.mem) c.canonicalInput
  obtain ⟨_,entered,_,rfl,entry,initialView⟩ := start c
  rw [← projections_plan] at firstPlan
  obtain ⟨middle,earlier,firstWalk,firstRoute,compareAt,stepView,stepMem,stepReduced,_⟩ :=
    run_plan c exact_sites.1 member_projection entry initialView (c.canonicalInput false) (c.canonicalInput true)
      (fun _ _ h => by cases h) firstPlan
  let x := xCompared middle
  let y := yCompared x
  obtain ⟨compareX,xReady,xMem,xMask⟩ := compare_path c compareAt exact_replay_selectors.1 2 3 rfl rfl (by decide +kernel)
  obtain ⟨compareY,yReady,yMem,yMask⟩ := compare_path c xReady exact_replay_selectors.2.1 4 5 rfl rfl (by decide +kernel)
  have unchanged : y.mem = middle.mem := yMem.trans xMem
  have sameValues : View (layout c.cpu) (byteView y.mem) (input c.cpu false) (input c.cpu true) mid := by
    rw [unchanged]
    exact stepView
  rw [← generic_plan] at secondPlan
  obtain ⟨out,tail,tailRun,tailWalk,tailReady,tailView,tailMem,_,held⟩ :=
    run_plan c exact_sites.2 member_generic yReady sameValues (c.canonicalInput false) (c.canonicalInput true)
      stepReduced secondPlan
  have slots : mid 2 = some (projectionValues (decode (initialPoint c.cpu false)) (decode (initialPoint c.cpu true))).1 ∧
      mid 3 = some (projectionValues (decode (initialPoint c.cpu false)) (decode (initialPoint c.cpu true))).2.1 ∧
      mid 4 = some (projectionValues (decode (initialPoint c.cpu false)) (decode (initialPoint c.cpu true))).2.2.1 ∧
      mid 5 = some (projectionValues (decode (initialPoint c.cpu false)) (decode (initialPoint c.cpu true))).2.2.2 := by
    cases ha : mid 2 <;> cases hb : mid 3 <;> cases hc : mid 4 <;> cases hd : mid 5 <;>
      simp [projected,ha,hb,hc,hd] at projectValues ⊢
    exact ⟨congrArg Prod.fst projectValues,congrArg (fun p => p.2.1) projectValues,
      congrArg (fun p => p.2.2.1) projectValues,congrArg (fun p => p.2.2.2) projectValues⟩
  have valueX : x.regs.get .r14 = mask (projectionX c.cpu) := by
    rw [show x.regs.get .r14 = _ from xMask,stepView.initialized 2 _ slots.1,stepView.initialized 3 _ slots.2.1]
    rfl
  have valueY : y.regs.get .r15 = mask (projectionY c.cpu) := by
    rw [show y.regs.get .r15 = _ from yMask,show (execute (compareCode 192 288 .r14) middle).mem = middle.mem from xMem,
      stepView.initialized 4 _ slots.2.2.1,stepView.initialized 5 _ slots.2.2.2]
    rfl
  have keepX : y.regs.get .r14 = x.regs.get .r14 :=
    comparison_keeps x 384 480 .r15 .r14 xReady.ready.live
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have captureRun : Path c.cpu c.authority c.cpu (wrapperEvents capture c.cpu) (captured c.cpu) := by
    rw [show wrapperEvents capture c.cpu = wrapperEvents capture c.cpu ++ [] by simp]
    exact .localSegment (by rw [c.pc]; exact entered) (.nil _)
  have compareRun : Path c.cpu c.authority middle
      (selectorEvents (compareCode 192 288 .r14) middle ++ selectorEvents (compareCode 384 480 .r15) x) y := by
    have together := compareX.append compareY
    have qualified : Crypto.X86_64.Linked.LinkedReplay (family c.cpu.rip) c.authority middle
      (selectorEvents (compareCode 192 288 .r14) middle ++ selectorEvents (compareCode 384 480 .r15) x) y := by
      rw [c.pc]
      exact together
    simpa only [List.append_nil] using (Path.localSegment qualified (Path.nil y))
  have full := ((captureRun.append firstWalk).append compareRun).append tailRun
  have saved (p : Val) (present : (savedArea c.cpu).Contains p) :
      out.mem.read p = (Crypto.HMACSHA256.X86_64.pushedMemory c.cpu 6).read p :=
    (keep_saved c p present tailMem).trans ((congrArg (fun m : Mem => m.read p) unchanged).trans
      ((keep_saved c p present stepMem).trans (congrArg (fun m : Mem => m.read p) (capture_effect c.cpu c.live).memory)))
  have outside (p : Val) (away : ¬(stackRegion c.cpu).Contains p) :
      (byteView out.mem).cells p = (byteView c.cpu.mem).cells p := by
    have noSpill := fun h => away (spill_inside c p h)
    have noWork := fun h => away (work_inside c p h)
    have early := capture_outside c p (fun h => away (saved_inside c p h))
    exact (tailMem.outside (layout_valid c) p noSpill noWork).trans
      ((congrArg (fun m : Mem => (byteView m).cells p) unchanged).trans
        ((stepMem.outside (layout_valid c) p noSpill noWork).trans
          (congrArg (fun b => some (none,b)) early)))
  let observed := (((wrapperEvents capture c.cpu ++ earlier) ++ selectorEvents (compareCode 192 288 .r14) middle) ++
      selectorEvents (compareCode 384 480 .r15) x) ++ tail
  have transcript : CoreRoute c out observed := ⟨middle,earlier,tail,firstRoute,compareAt,tailWalk,rfl⟩
  exact ⟨out,_,by simpa only [observed,List.append_assoc] using full,transcript,
    ⟨tailReady,computed_point tailView resultValues,
      held.1.trans (keepX.trans valueX),held.2.trans valueY,saved,outside,fun side i => by cases side <;> exact tailView.source _ i⟩⟩

end Crypto.BlsG2Add.X86_64
