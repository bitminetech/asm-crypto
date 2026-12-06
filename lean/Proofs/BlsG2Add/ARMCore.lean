import Proofs.BlsG2Add.ARMFrames
import Proofs.BlsG2Add.ARMPredicates
import Proofs.BlsG2Add.Output

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5500000

namespace Crypto.BlsG2Add.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.BlsG2Double (pointRegion pointValue readPoint decode coordinates)
open Crypto.BlsFp6Mul (reduced fromFp2)
open Crypto.HMACSHA256.ARM64 (frameMem)

def input (s : State) (side : Bool) := inputValue (layout s) s.mem side

def initialPoint (s : State) (side : Bool) := readPoint s.mem (source (layout s) side)

def firstZero (s : State) := pairZero (input s false 2)

def secondZero (s : State) := pairZero (input s true 2)

def projectionX (s : State) : Bool :=
  let p := project (decode (initialPoint s false)) (decode (initialPoint s true))
  pairEqual (fromFp2 p.u1) (fromFp2 p.u2)

def projectionY (s : State) : Bool :=
  let p := project (decode (initialPoint s false)) (decode (initialPoint s true))
  pairEqual (fromFp2 p.s1) (fromFp2 p.s2)

def genericPoint (s : State) := coordinates (polynomial (decode (initialPoint s false)) (decode (initialPoint s true)))

structure CoreRoute {base : Word} (c : Invocation base) (out : State) (events : List InstructionObservation) : Prop where
  path : ∃ projected generic, ∃ captureEvents projectEvents compareEvents genericEvents,
    Replay (Image.wrapper.program base) c.cpu capture captureEvents (captured c.cpu) ∧
    StagesReplay base c.cpu projectionSites (captured c.cpu) projectEvents projected ∧
    AtWrapper base c.cpu projected 164 ∧
    Replay (Image.wrapper.program base) projected compareCode compareEvents (runDecoded compareCode projected) ∧
    StagesReplay base c.cpu genericSites (runDecoded compareCode projected) genericEvents generic ∧
    AtWrapper base c.cpu generic 816 ∧
    out = generic ∧ events = ((captureEvents ++ projectEvents) ++ compareEvents) ++ genericEvents

structure CoreOutput {base : Word} (c : Invocation base) (out : State) : Prop where
  located : AtWrapper base c.cpu out 816
  generic : pointValue out.mem (genericBase (layout c.cpu)) = genericPoint c.cpu
  masks : ProjectionMasks out (projectionX c.cpu) (projectionY c.cpu)
  saved : ∀ p, (savedRegion c.cpu).Contains p → out.mem.cells p = (frameMem c.cpu 96#64).cells p
  outside : ∀ p, ¬(stackRegion c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

theorem native_core {base : Word} (c : Invocation base) (aligned : base.toNat % 4 = 0) :
    ∃ out events, LinkedExecution base c.cpu events out ∧ CoreRoute c out events ∧ CoreOutput c out := by
  obtain ⟨mid,final,firstPlan,projectValues,secondPlan,resultValues⟩ := native_plan (layout c.cpu) c.cpu.mem c.canonical
  obtain ⟨entryEvents,entryReplay,entryPath,entered⟩ := capture_run c
  have initialView : View (layout c.cpu) (captured c.cpu).mem (input c.cpu false) (input c.cpu true)
      (fun _ => none) := by
    constructor
    · intro side i
      cases side
      · exact capture_keeps_inputs c false i
      · exact capture_keeps_inputs c true i
    · intro i n h
      cases h
  rw [← exact_plan.1] at firstPlan
  obtain ⟨middle,stepEvents,steps,stepReplay,stepReady,stepView,stepMem,stepReduced⟩ :=
    run_plan c aligned exact_sites.1 entered initialView (c.canonical false) (c.canonical true)
      (fun _ _ h => by cases h) firstPlan
  let compared := runDecoded compareCode middle
  obtain ⟨compareEvents,comparison,compareRun,comparedReady,unchanged,comparedMasks⟩ := compare_path c stepReady
  have sameValues : View (layout c.cpu) compared.mem (input c.cpu false) (input c.cpu true) mid := by
    rw [unchanged]
    exact stepView
  rw [← exact_plan.2] at secondPlan
  obtain ⟨out,tail,tailRun,tailReplay,tailReady,tailView,tailMem,_⟩ :=
    run_plan c aligned exact_sites.2 comparedReady sameValues (c.canonical false) (c.canonical true) stepReduced secondPlan
  have slots : mid 2 = some (projectionValues (decode (initialPoint c.cpu false)) (decode (initialPoint c.cpu true))).1 ∧
      mid 3 = some (projectionValues (decode (initialPoint c.cpu false)) (decode (initialPoint c.cpu true))).2.1 ∧
      mid 4 = some (projectionValues (decode (initialPoint c.cpu false)) (decode (initialPoint c.cpu true))).2.2.1 ∧
      mid 5 = some (projectionValues (decode (initialPoint c.cpu false)) (decode (initialPoint c.cpu true))).2.2.2 := by
    cases ha : mid 2 <;> cases hb : mid 3 <;> cases hc : mid 4 <;> cases hd : mid 5 <;>
      simp [projected,ha,hb,hc,hd] at projectValues ⊢
    exact ⟨congrArg Prod.fst projectValues,congrArg (fun p => p.2.1) projectValues,
      congrArg (fun p => p.2.2.1) projectValues,congrArg (fun p => p.2.2.2) projectValues⟩
  have chosenMasks : ProjectionMasks compared (projectionX c.cpu) (projectionY c.cpu) := by
    obtain ⟨maskX,maskY⟩ := comparedMasks
    rw [stepView.initialized 2 _ slots.1,stepView.initialized 3 _ slots.2.1] at maskX
    rw [stepView.initialized 4 _ slots.2.2.1,stepView.initialized 5 _ slots.2.2.2] at maskY
    exact ⟨maskX,maskY⟩
  have held := stages_keep_masks tailReplay
  refine ⟨out,_,((entryPath.append steps).append compareRun).append tailRun,
    ⟨⟨middle,out,entryEvents,stepEvents,compareEvents,tail,entryReplay,stepReplay,stepReady,comparison,tailReplay,tailReady,rfl,rfl⟩⟩,
    ⟨tailReady,computed_point tailView resultValues,⟨held.1.trans chosenMasks.x,held.2.trans chosenMasks.y⟩,?_,?_⟩⟩
  · intro p hit
    exact (plan_keeps_save c tailMem p hit).trans ((congrArg (fun m : Arm64.Memory => m.cells p) unchanged).trans
      ((plan_keeps_save c stepMem p hit).trans (congrArg (fun m : Arm64.Memory => m.cells p) (capture_spec c).memory)))
  · intro p away
    exact (plan_outside_stack c tailMem p away).trans ((congrArg (fun m : Arm64.Memory => m.cells p) unchanged).trans
      ((plan_outside_stack c stepMem p away).trans (capture_outside c p (fun hit => away (saved_inside c p hit)))))

end Crypto.BlsG2Add.ARM64
