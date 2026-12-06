import Proofs.BlsG2Add.RISCVProjection
import Proofs.BlsG2Add.Output

set_option autoImplicit false
set_option maxRecDepth 17500
set_option maxHeartbeats 7000000

namespace Crypto.BlsG2Add.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.BlsG2Double (pointRegion pointValue readPoint decode coordinates)
open Crypto.BlsFp6Mul (reduced fromFp2)

def input (s : CPU) (side : Bool) := inputValue (layout s) s.mem side

def initialPoint (s : CPU) (side : Bool) := readPoint s.mem (source (layout s) side)

def firstZero (s : CPU) := pairZero (input s false 2)

def secondZero (s : CPU) := pairZero (input s true 2)

def projectionX (s : CPU) : Bool :=
  let p := project (decode (initialPoint s false)) (decode (initialPoint s true))
  pairEqual (fromFp2 p.u1) (fromFp2 p.u2)

def projectionY (s : CPU) : Bool :=
  let p := project (decode (initialPoint s false)) (decode (initialPoint s true))
  pairEqual (fromFp2 p.s1) (fromFp2 p.s2)

def genericPoint (s : CPU) := coordinates (polynomial (decode (initialPoint s false)) (decode (initialPoint s true)))

def xCompare (s : CPU) := assembledComparison s 192 288 20
def yCompare (s : CPU) := assembledComparison s 384 480 21

theorem x_compare_code : ComparisonSites 150 192 288 20 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem y_compare_code : ComparisonSites 196 384 480 21 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

structure CoreRoute {base : Addr} (c : Invocation base) (out : CPU) (events : List (List Access)) : Prop where
  path : ∃ middle, ∃ projectionEvents genericEvents,
    StagesWalk c projectionSites (captured c.cpu) projectionEvents middle ∧
    AtWrapper c.cpu middle 150 ∧
    StagesWalk c genericSites (yCompare (xCompare middle)) genericEvents out ∧
    events = (((Crypto.AES128CTR.RISCV64.observations (aesOps capture) c.cpu ++ projectionEvents) ++
      compareEvents middle 192 288 20) ++ compareEvents (xCompare middle) 384 480 21) ++ genericEvents

structure CoreOutput {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  located : AtWrapper c.cpu out 450
  generic : pointValue out.mem (genericBase (layout c.cpu)) = genericPoint c.cpu
  xMask : out.reg 20#5 = mask (projectionX c.cpu)
  yMask : out.reg 21#5 = mask (projectionY c.cpu)
  saved : ∀ p, (savedArea c.cpu).Contains p → out.mem.cells p = (savedMemory c.cpu).cells p
  outside : ∀ p, ¬(stackRegion c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p
  inputs : ∀ side i, inputValue (layout c.cpu) out.mem side i = input c.cpu side i

private theorem compare_ready {base : Addr} (c : Invocation base) {s : CPU} {off : Nat} {left right : Addr} {d : Reg}
    {events : List (List Access)} (ready : AtWrapper c.cpu s off)
    (walk : Path c.cpu s events (assembledComparison s left right d))
    (loc : (assembledComparison s left right d).pc = c.cpu.pc+BitVec.ofNat 64 (off+46))
    (keeps : ∀ r ∈ ([9,18,19,2] : List Reg), (assembledComparison s left right d).reg r = s.reg r) :
    AtWrapper c.cpu (assembledComparison s left right d) (off+46) :=
  adjust_pointer c ready walk _ loc (keeps 9 (by decide)) (keeps 18 (by decide))
    (keeps 19 (by decide)) (keeps 2 (by decide))

private theorem x_keeps (s : CPU) (r : Reg) (hit : r ∈ ([9,18,19,2] : List Reg)) :
    (xCompare s).reg r = s.reg r := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl <;>
    exact comparison_keeps s 192 288 20 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem y_keeps (s : CPU) (r : Reg) (hit : r ∈ ([9,18,19,2] : List Reg)) :
    (yCompare s).reg r = s.reg r := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl <;>
    exact comparison_keeps s 384 480 21 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem native_core {base : Addr} (c : Invocation base) :
    ∃ out events, Path c.cpu c.cpu events out ∧ CoreRoute c out events ∧ CoreOutput c out := by
  obtain ⟨mid,final,firstPlan,projectValues,secondPlan,resultValues⟩ := native_plan (layout c.cpu) c.cpu.mem c.canonical
  obtain ⟨entered,entry,initialView⟩ := capture_path c
  rw [← exact_plan.1] at firstPlan
  obtain ⟨middle,earlier,firstRun,firstWalk,compareAt,stepView,stepMem,stepReduced,_⟩ :=
    run_plan c exact_sites.1 entry initialView (c.canonical false) (c.canonical true)
      (fun _ _ h => by cases h) firstPlan
  let x := xCompare middle
  let y := yCompare x
  obtain ⟨compareX,xMem,xPC,xMask⟩ := compare_native c compareAt x_compare_code 2 3 rfl rfl (by decide)
  have xReady : AtWrapper c.cpu x 196 := compare_ready c compareAt compareX xPC (x_keeps _)
  obtain ⟨compareY,yMem,yPC,yMask⟩ := compare_native c xReady y_compare_code 4 5 rfl rfl (by decide)
  have yReady : AtWrapper c.cpu y 242 := compare_ready c xReady compareY yPC (y_keeps _)
  have unchanged : y.mem = middle.mem := yMem.trans xMem
  have sameValues : View (layout c.cpu) y.mem (input c.cpu false) (input c.cpu true) mid := by
    rw [unchanged]
    exact stepView
  rw [← exact_plan.2] at secondPlan
  obtain ⟨out,tail,tailRun,tailWalk,tailReady,tailView,tailMem,_,held⟩ :=
    run_plan c exact_sites.2 yReady sameValues (c.canonical false) (c.canonical true) stepReduced secondPlan
  have slots : mid 2 = some (projectionValues (decode (initialPoint c.cpu false)) (decode (initialPoint c.cpu true))).1 ∧
      mid 3 = some (projectionValues (decode (initialPoint c.cpu false)) (decode (initialPoint c.cpu true))).2.1 ∧
      mid 4 = some (projectionValues (decode (initialPoint c.cpu false)) (decode (initialPoint c.cpu true))).2.2.1 ∧
      mid 5 = some (projectionValues (decode (initialPoint c.cpu false)) (decode (initialPoint c.cpu true))).2.2.2 := by
    cases ha : mid 2 <;> cases hb : mid 3 <;> cases hc : mid 4 <;> cases hd : mid 5 <;>
      simp [projected,ha,hb,hc,hd] at projectValues ⊢
    exact ⟨congrArg Prod.fst projectValues,congrArg (fun p => p.2.1) projectValues,
      congrArg (fun p => p.2.2.1) projectValues,congrArg (fun p => p.2.2.2) projectValues⟩
  have valueX : x.reg 20#5 = mask (projectionX c.cpu) := by
    rw [show x.reg 20#5 = _ from xMask,stepView.initialized 2 _ slots.1,stepView.initialized 3 _ slots.2.1]
    rfl
  have valueY : y.reg 21#5 = mask (projectionY c.cpu) := by
    rw [show y.reg 21#5 = _ from yMask,show x.mem = middle.mem from xMem,
      stepView.initialized 4 _ slots.2.2.1,stepView.initialized 5 _ slots.2.2.2]
    rfl
  have keepX : y.reg 20#5 = x.reg 20#5 :=
    comparison_keeps x 384 480 21 20 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have keepSaved p (hit : (savedArea c.cpu).Contains p) : out.mem.cells p = (savedMemory c.cpu).cells p := by
    have keepSpill := fun h => saved_away_spill c p ⟨hit,h⟩
    have keepWork := fun h => saved_away_work c p ⟨hit,h⟩
    exact (tailMem.outside (layout_valid c) p keepSpill keepWork).trans
      ((congrArg (fun m : Arm64.Memory => m.cells p) unchanged).trans
        ((stepMem.outside (layout_valid c) p keepSpill keepWork).trans
          (congrArg (fun m : Arm64.Memory => m.cells p) (capture_memory c.cpu))))
  have keepOutside p (away : ¬(stackRegion c.cpu).Contains p) : out.mem.cells p = c.cpu.mem.cells p := by
    have keepSpill := fun h => away (spill_inside c p h)
    have keepWork := fun h => away (work_inside c p h)
    exact (tailMem.outside (layout_valid c) p keepSpill keepWork).trans
      ((congrArg (fun m : Arm64.Memory => m.cells p) unchanged).trans
        ((stepMem.outside (layout_valid c) p keepSpill keepWork).trans
          (capture_outside c p (fun hit => away (saved_inside c p hit)))))
  refine ⟨out,_,(((entered.append firstRun).append compareX).append compareY).append tailRun,
    ⟨middle,earlier,tail,firstWalk,compareAt,tailWalk,rfl⟩,
    ⟨tailReady,computed_point tailView resultValues,held.1.trans (keepX.trans valueX),
      held.2.trans valueY,keepSaved,keepOutside,fun side i => by cases side <;> exact tailView.source _ i⟩⟩

end Crypto.BlsG2Add.RISCV64
