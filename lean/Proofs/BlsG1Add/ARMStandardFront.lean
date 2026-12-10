import Proofs.BlsG1Add.ARMStandardSelectorComplete
import Proofs.BlsG1Add.ARMStandardReturn

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3500000

namespace Crypto.BlsG1Add.Standard.ARM64

open Crypto.BlsG1Add
open Crypto.BlsG1Add.ARM64
open Arm64 (State)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.HMACSHA256.ARM64 (decodedEvents frameMem)
open Crypto.BlsG1Double (pointRegion pointValue readPoint coordinates decode point_value decode_coordinates)
open Crypto.BlsFpNeg (modulus Words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Mul (fieldValue read_field_agree)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.BlsFp12Mul.ARM64 (view)

def firstPoint (s : State) := readPoint s.mem (layout s).first
def secondPoint (s : State) := readPoint s.mem (layout s).second

structure FrontTranscript (base : Word) (before : State) (events : List InstructionObservation) : Prop where
  fragments : ∃ afterPlan afterDouble entry cap work dc de sc,
    ∃ (child : BlsG1Double.Standard.ARM64.Invocation (doubleBase base)) (restricted : State),
    Replay (Image.wrapper.program base) before capture cap (captured before) ∧
    StagesReplay base before sites (captured before) work afterPlan ∧
    AtWrapper base before afterPlan 508 ∧
    AtWrapper base before afterDouble 520 ∧
    entry = doubleEntered afterPlan ∧ AtDouble base before entry ∧ child.cpu = view (nestedScope base entry) entry ∧
    BlsG1Double.Standard.ARM64.Transcript (doubleBase base) child.cpu restricted de ∧
    dc = decodedEvents doubleArgs afterPlan ++ [instructionObservation doubleCall (doubleArguments afterPlan)] ∧
    sc = (decodedEvents selectArgs afterDouble ++ [instructionObservation selectCall (selectorArgs afterDouble)]) ++
      decodedEvents selectorEntryCode (selectReached afterDouble) ∧
    events = cap ++ work ++ dc ++ de ++ sc

structure Front {base : Word} (c : Invocation base) (out : State) : Prop where
  ready : AtSelector base c.cpu out 8
  input : SelectorInputs out (firstPoint c.cpu) (secondPoint c.cpu)
  one : (readWords out.mem (onePool base).base).value = 2^384%modulus
  saved : ∀ p, (savedRegion c.cpu).Contains p → out.mem.cells p = (frameMem c.cpu 96#64).cells p
  outside : ∀ p, ¬(stackRegion c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

private theorem observed_some {α : Type} {work : Fin 15 → Option α} {a b c d x y z : α}
    (known : observed work = some (a,b,c,d,x,y,z)) :
    work 2 = some a ∧ work 3 = some b ∧ work 4 = some c ∧ work 5 = some d ∧
      work 12 = some x ∧ work 13 = some y ∧ work 14 = some z := by
  unfold observed at known
  cases h₂ : work 2 with
  | none => simp [h₂] at known
  | some v₂ =>
    cases h₃ : work 3 with
    | none => simp [h₂,h₃] at known
    | some v₃ =>
      cases h₄ : work 4 with
      | none => simp [h₂,h₃,h₄] at known
      | some v₄ =>
        cases h₅ : work 5 with
        | none => simp [h₂,h₃,h₄,h₅] at known
        | some v₅ =>
          cases h₁₂ : work 12 with
          | none => simp [h₂,h₃,h₄,h₅,h₁₂] at known
          | some v₁₂ =>
            cases h₁₃ : work 13 with
            | none => simp [h₂,h₃,h₄,h₅,h₁₂,h₁₃] at known
            | some v₁₃ =>
              cases h₁₄ : work 14 with
              | none => simp [h₂,h₃,h₄,h₅,h₁₂,h₁₃,h₁₄] at known
              | some v₁₄ =>
                simpa [h₂,h₃,h₄,h₅,h₁₂,h₁₃,h₁₄] using known

attribute [local irreducible] captured doubleEntered selectEntered

theorem run_front {base : Word} (c : Invocation base) :
    ∃ out events, FamilyPath base c.cpu events out ∧ Front c out ∧ FrontTranscript base c.cpu events := by
  let l := layout c.cpu
  let p := firstPoint c.cpu
  let q := secondPoint c.cpu
  obtain ⟨result, exactWork, shown⟩ := calculated l c.cpu.mem c.canonical
  obtain ⟨cap, captureRun, start, inside⟩ := capture_run c
  have init : View l (captured c.cpu).mem (inputValue l c.cpu.mem false) (inputValue l c.cpu.mem true)
      (fun _ => none) := ⟨capture_keeps_inputs c false, capture_keeps_inputs c true, by intro i x bad; cases bad⟩
  obtain ⟨t, middle, middleRun, middleProof, atDouble, display, wrote⟩ := run_plan c exact_sites inside init
    (c.canonical false) (c.canonical true) (by intro i x bad; cases bad) (exact_plan.symm ▸ exactWork)
  have canonical (j : Fin 3) : inputValue l t.mem false j < modulus := by
    rw [display.first]
    exact c.canonical false j
  obtain ⟨call, linkage, enter, namedCall⟩ := linked_double_call atDouble canonical
  let entry := doubleEntered t
  obtain ⟨after, deep, deepRun, deepResult, borrowed⟩ := run_double c enter
  obtain ⟨child, restricted, viewEq, childRun⟩ := borrowed
  obtain ⟨last, lastRun, installed, mem, namedSelect⟩ := linked_select_call deepResult.continuation
  let out := selectEntered after
  have callMem : entry.mem = t.mem := double_entered_memory t
  have frontMemory (x : Word) (elsewhere : ¬(stackRegion c.cpu).Contains x) :
      out.mem.cells x = c.cpu.mem.cells x := by
    rw [mem]
    have pOut : ¬(pointRegion (l.work+288#64)).Contains x :=
      fun hit => elsewhere (point_inside c 288 (by decide) x hit)
    have pStack : ¬(BlsG1Double.Standard.ARM64.stackRegion entry).Contains x := by
      rw [double_stack enter]
      exact fun h => elsewhere (slice_inside _ _ _ c.stackValid (by change 608 ≤ 1424; decide) (by decide) x h)
    rw [deepResult.frame x pOut pStack, callMem,
      wrote.outside (layout_valid c) x (fun hit => elsewhere (spill_inside c x hit))
        (fun hit => elsewhere (work_inside c x hit))]
    exact capture_outside c x (fun h => elsewhere (saved_inside c x h))
  have saved (x : Word) (inSaved : (savedRegion c.cpu).Contains x) :
      out.mem.cells x = (frameMem c.cpu 96#64).cells x := by
    have region := inSaved
    rw [saved_slice] at region
    have pOut : ¬(pointRegion (l.work+288#64)).Contains x := by
      rw [← enter.dst]
      change ¬(pointRegion (BlsG1Double.Standard.ARM64.layout entry).destination).Contains x
      rw [double_output enter]
      exact fun z => slices_disjoint _ 896 144 1328 96 c.stackValid (by decide)
        (by change _ ≤ 1424; decide) (by decide) (by decide) x ⟨z, region⟩
    have pStack : ¬(BlsG1Double.Standard.ARM64.stackRegion entry).Contains x := by
      rw [double_stack enter]
      exact fun z => slices_disjoint _ 0 608 1328 96 c.stackValid (by decide)
        (by change _ ≤ 1424; decide) (by decide) (by decide) x ⟨z, region⟩
    have pSpill : ¬l.spill.Contains x := by
      rw [spill_slice]
      exact fun z => slices_disjoint _ 576 32 1328 96 c.stackValid (by decide)
        (by change _ ≤ 1424; decide) (by decide) (by decide) x ⟨z, region⟩
    have pWork : ¬(workRegion l).Contains x := by
      rw [work_slice]
      exact fun z => slices_disjoint _ 608 720 1328 96 c.stackValid (by decide)
        (by change _ ≤ 1424; decide) (by decide) (by decide) x ⟨z, region⟩
    rw [mem, deepResult.frame x pOut pStack, callMem, wrote.outside (layout_valid c) x pSpill pWork, (capture_spec c).memory]
  have original (second : Bool) :
      pointValue out.mem (source l second) = coordinates (decode (readPoint c.cpu.mem (source l second))) := by
    refine (point_agrees _ _ _ (c.sourceValid second) ?_).trans
      ((point_value _ _).trans (decode_coordinates _ (source_canonical l c.cpu.mem second (c.canonical second))).symm)
    exact fun x held => frontMemory x (fun hit => c.stackSource second x ⟨hit, held⟩)
  have entryInput : pointValue entry.mem l.first = pointValue c.cpu.mem l.first := by
    rw [callMem]
    apply point_agrees _ _ _ (c.sourceValid false)
    intro x hit
    have away : ¬(stackRegion c.cpu).Contains x := fun h => c.stackSource false x ⟨h, hit⟩
    exact (wrote.outside (layout_valid c) x (fun h => away (spill_inside c x h))
      (fun h => away (work_inside c x h))).trans (capture_outside c x (fun h => away (saved_inside c x h)))
  have sameFirst : readPoint entry.mem l.first = p := by
    unfold p firstPoint readPoint
    have hx := words_injective (congrArg Prod.fst entryInput)
    have hy := words_injective (congrArg (fun t : Nat × Nat × Nat => t.2.1) entryInput)
    have hz := words_injective (congrArg (fun t : Nat × Nat × Nat => t.2.2) entryInput)
    rw [hx, hy, hz]
  have survives (j : Fin 15) (low : j.val < 6 ∨ 9 ≤ j.val) :
      temporaryValue l out.mem j = temporaryValue l t.mem j := by
    rw [mem]
    apply congrArg Words.value
    apply read_field_agree _ (workSlot_valid (layout_valid c) j)
    intro x member
    have member' : (slice (stackRegion c.cpu) (608 + 48*j.val) 48).Contains x := by
      have eq : workSlot l j = slice (stackRegion c.cpu) (608 + 48*j.val) 48 := by
        unfold workSlot
        rw [work_slice]
        simp [slice, BitVec.ofNat_add, BitVec.add_assoc]
      exact eq ▸ member
    have up := j.isLt
    have pStack : ¬(BlsG1Double.Standard.ARM64.stackRegion entry).Contains x := by
      rw [double_stack enter]
      exact fun z => slices_disjoint _ 0 608 (608+48*j.val) 48 c.stackValid
        (by omega) (by change _ ≤ 1424; omega) (by decide) (by decide) x ⟨z,member'⟩
    have pOut : ¬(pointRegion (l.work+288#64)).Contains x := by
      rw [← enter.dst]
      change ¬(pointRegion (BlsG1Double.Standard.ARM64.layout entry).destination).Contains x
      rw [double_output enter]
      intro z
      rcases low with earlier | later
      · exact slices_disjoint _ (608+48*j.val) 48 896 144 c.stackValid
          (by omega) (by change _ ≤ 1424; decide) (by decide) (by decide) x ⟨member',z⟩
      · exact slices_disjoint _ 896 144 (608+48*j.val) 48 c.stackValid
          (by omega) (by change _ ≤ 1424; omega) (by decide) (by decide) x ⟨z,member'⟩
    rw [deepResult.frame x pOut pStack, callMem]
  have vals := observed_some shown
  have raw (i : Fin 15) (v : Nat) (here : result i = some v) (apart : i.val < 6 ∨ 9 ≤ i.val) :
      temporaryValue l out.mem i = v :=
    (survives i apart).trans (display.initialized i v here)
  have one : (readWords out.mem (onePool base).base).value = 2^384%modulus := by
    rw [← c.oneMatches]
    apply congrArg Words.value
    exact read_field_agree _ c.oneValid (fun x held =>
      frontMemory x (fun h => c.stackOne x ⟨h, held⟩))
  have actual : SelectorInputs out p q := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [installed.args.first]
      exact original false
    · rw [installed.args.second]
      exact original true
    · rw [installed.args.work]
      have y : (l.work+576#64)+48#64 = l.work+624#64 := by rw [BitVec.add_assoc]; rfl
      have z : (l.work+576#64)+96#64 = l.work+672#64 := by rw [BitVec.add_assoc]; rfl
      change pointValue out.mem (l.work+576#64) = _
      unfold pointValue
      rw [y,z]
      exact Prod.ext (raw 12 _ vals.2.2.2.2.1 (by decide))
        (Prod.ext (raw 13 _ vals.2.2.2.2.2.1 (by decide)) (raw 14 _ vals.2.2.2.2.2.2 (by decide)))
    · rw [installed.args.work, mem, deepResult.value, sameFirst]
      rfl
    · rw [installed.args.work]
      exact raw 2 _ vals.1 (by decide)
    · rw [installed.args.work]
      exact raw 3 _ vals.2.1 (by decide)
    · rw [installed.args.work]
      exact raw 4 _ vals.2.2.1 (by decide)
    · rw [installed.args.work]
      exact raw 5 _ vals.2.2.2.1 (by decide)
  exact ⟨out, _, ((((to_family_path start).append (to_family_path middleRun)).append linkage).append deepRun).append lastRun,
    ⟨installed, actual, one, saved, frontMemory⟩,
    ⟨t, after, entry, cap, middle, call, deep, last, child, restricted,
      captureRun, middleProof, atDouble, deepResult.continuation, rfl, enter, viewEq, childRun, namedCall, namedSelect, rfl⟩⟩

end Crypto.BlsG1Add.Standard.ARM64
