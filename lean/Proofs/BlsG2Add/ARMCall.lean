import Proofs.BlsG2Add.ARMEmission
import Proofs.BlsG2Add.ARMCore

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 9000000

namespace Crypto.BlsG2Add.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.BlsG2Double (pointRegion pointValue point_value readPoint)
open Crypto.BlsG2Double.ARM64 (ReturnFacts)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.ARM64 (readWords nthWord)
open Crypto.BlsFp2Add.ARM64 (words_from_read)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

structure CallResult {base : Word} (c : Invocation base) (out : State) : Prop where
  caller : ReturnFacts c.cpu out
  status : out.readReg64 .x0 = 0#64
  value : pointValue out.mem (layout c.cpu).destination =
    reference (initialPoint c.cpu false) (initialPoint c.cpu true)
  outside : ∀ p, ¬(stackRegion c.cpu).Contains p → ¬(pointRegion (layout c.cpu).destination).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

structure CallRoute {base : Word} (c : Invocation base) (out : State)
    (events : List InstructionObservation) : Prop where
  phases : ∃ core doubled restricted, ∃ entered : AtDouble base c.cpu (enteredDouble core),
    ∃ coreEvents setupEvents doubleEvents identityEvents emissionEvents returnEvents,
    CoreRoute c core coreEvents ∧
    Replay (Image.wrapper.program base) core doubleArguments setupEvents (beforeDouble core) ∧
    BlsG2Double.ARM64.Transcript (doubleBase base) (doubleInvocation c entered).cpu restricted doubleEvents ∧
    Doubled c (enteredDouble core) doubled ∧
    AtWrapper base c.cpu (runDecoded identityCode doubled) 1004 ∧
    Replay (Image.wrapper.program base) doubled identityCode identityEvents (runDecoded identityCode doubled) ∧
    EmissionRoute c (runDecoded identityCode doubled) (atSelect (runDecoded identityCode doubled))
      (selectedStates (atSelect (runDecoded identityCode doubled)) 36) emissionEvents ∧
    ReturnReady c (selectedStates (atSelect (runDecoded identityCode doubled)) 36) ∧
    Replay (Image.wrapper.program base) (selectedStates (atSelect (runDecoded identityCode doubled)) 36)
      release returnEvents out ∧
    events = ((((coreEvents ++ (setupEvents ++ [instructionObservation doubleCall (beforeDouble core)]))
      ++ doubleEvents) ++ identityEvents) ++ emissionEvents) ++ returnEvents

private theorem input_same {base : Word} (c : Invocation base) {m n : Arm64.Memory} (side : Bool) (i : Fin 3)
    (same : ∀ p, ¬(stackRegion c.cpu).Contains p → m.cells p = n.cells p) :
    inputValue (layout c.cpu) m side i = inputValue (layout c.cpu) n side i := by
  unfold inputValue
  apply congrArg Crypto.BlsFp2Add.Coefficients.values
  apply BlsFp6Neg.fp2_bytes_agree _ _ (inputSlot_valid (layout_valid c) side i)
  intro p hit
  exact same p (fun stack => c.stackSource side p ⟨stack,inputSlot_inside (layout_valid c) side i p hit⟩)

private theorem one_keep {base : Word} (c : Invocation base) {m : Arm64.Memory}
    (same : ∀ p, ¬(stackRegion c.cpu).Contains p → m.cells p = c.cpu.mem.cells p) :
    (readWords m (oneRegion base).base).value = 2^384%modulus := by
  have constant : readWords m (oneRegion base).base = readWords c.cpu.mem (oneRegion base).base := by
    apply words_from_read
    intro i
    have readLane (mem : Arm64.Memory) (ptr : Word) (i : Fin 6) :
        nthWord (readWords mem ptr) i.val = mem.read64 (ptr + BitVec.ofNat 64 (8 * i.val)) := by
      fin_cases i <;> simp [nthWord,readWords]
    have n := readLane c.cpu.mem (oneRegion base).base i
    rw [n]
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    apply same
    intro collide
    have hit := caller_region_contains_offset _ c.oneValid (8 * i.val + j.val)
      (by change _ < 48; have := i.isLt; have := j.isLt; omega)
    exact c.stackOne _ ⟨collide,hit⟩
  rw [constant]
  exact c.oneMatches

attribute [local irreducible] runDecoded atSelect selectedStates captured

theorem native_call {base : Word} (c : Invocation base) (aligned : base.toNat % 4 = 0) :
    ∃ out events, LinkedExecution base c.cpu events out ∧ CallRoute c out events ∧ CallResult c out := by
  obtain ⟨core,coreEvents,coreRun,coreRoute,computed⟩ := native_core c aligned
  have valid (i : Fin 3) : reduced (inputValue (layout c.cpu) core.mem false i) := by
    rw [input_same c false i computed.outside]
    exact c.canonical false i
  obtain ⟨setupEvents,setupReplay,setupRun,entry,arrive⟩ := enter_double c computed.located valid
  let called := enteredDouble core
  obtain ⟨doubled,doubleEvents,restricted,doubleRun,doubleRoute,doubleValue⟩ := run_double c entry
  obtain ⟨identityEvents,identityReplay,identityRun,selectedEntry,identityMemory,zeroMasks,heldX,heldY⟩ :=
    identity_path c doubleValue.ready
  let tagged := runDecoded identityCode doubled
  have beforeDoubleOutside (p : Word) (away : ¬(stackRegion c.cpu).Contains p) :
      called.mem.cells p = c.cpu.mem.cells p := by
    rw [arrive.memory]
    exact computed.outside p away
  have doubledOutside (p : Word) (away : ¬(stackRegion c.cpu).Contains p) :
      doubled.mem.cells p = c.cpu.mem.cells p :=
    (double_outside_stack c entry doubleValue p away).trans (beforeDoubleOutside p away)
  have earlyOutside (p : Word) (away : ¬(stackRegion c.cpu).Contains p) :
      tagged.mem.cells p = c.cpu.mem.cells p := by
    rw [identityMemory]
    exact doubledOutside p away
  have first : tagged.readReg64 .x24 = mask (firstZero c.cpu) := by
    simpa only [firstZero,input,input_same c false 2 doubledOutside] using zeroMasks.first
  have second : tagged.readReg64 .x25 = mask (secondZero c.cpu) := by
    simpa only [secondZero,input,input_same c true 2 doubledOutside] using zeroMasks.second
  have mx := heldX.trans (doubleValue.keepsX.trans (arrive.firstMask.trans computed.masks.x))
  have my := heldY.trans (doubleValue.keepsY.trans (arrive.secondMask.trans computed.masks.y))
  have saved : ∀ p, (savedRegion c.cpu).Contains p → tagged.mem.cells p =
      (Crypto.HMACSHA256.ARM64.frameMem c.cpu 96#64).cells p := by
    intro p hit
    rw [identityMemory,double_keeps_tail c entry doubleValue 2496 96 (by decide) (by decide) (by decide)
      p (saved_slice c.cpu ▸ hit),arrive.memory]
    exact computed.saved p hit
  obtain ⟨emissionEvents,emitRun,emitRoute,selected⟩ :=
    emit c selectedEntry (one_keep c earlyOutside) first second mx my saved
  obtain ⟨returnEvents,returnReplay,returnRun⟩ := return_path c selected.returns
  obtain ⟨returnFacts,outputMemory,status⟩ := return_facts c selected.returns
  have generic : pointValue tagged.mem (genericBase (layout c.cpu)) = genericPoint c.cpu := by
    rw [identityMemory,← computed.generic]
    apply memory_point_agrees (generic_valid c)
    intro p hit
    have keep := double_keeps_tail c entry doubleValue 2208 288 (by decide) (by decide) (by decide)
      p (generic_region_slice c.cpu ▸ hit)
    rwa [arrive.memory] at keep
  have doubledPoint : pointValue tagged.mem (layout c.cpu).work =
      BlsG2Double.reference (initialPoint c.cpu false) := by
    rw [identityMemory,doubleValue.value]
    exact congrArg BlsG2Double.reference (source_point_same c false beforeDoubleOutside)
  have inputPoint (side : Bool) : pointValue tagged.mem (source (layout c.cpu) side) =
      nativeCoordinates (initialPoint c.cpu side) := by
    rw [point_value,source_point_same c side earlyOutside]
    rfl
  have trueRef := reference_selected (initialPoint c.cpu false) (initialPoint c.cpu true)
    (input_canonical _ _ false (c.canonical false)) (input_canonical _ _ true (c.canonical true))
  have pointP : pointValue tagged.mem (layout c.cpu).first = nativeCoordinates (initialPoint c.cpu false) :=
    inputPoint false
  have pointQ : pointValue tagged.mem (layout c.cpu).second = nativeCoordinates (initialPoint c.cpu true) :=
    inputPoint true
  have zero (side : Bool) : input c.cpu side 2 = BlsG2Double.representative (initialPoint c.cpu side).z := by
    change (BlsFp6Neg.readFp2 c.cpu.mem (source (layout c.cpu) side + 192#64)).values =
      BlsG2Double.representative (BlsFp6Neg.readFp2 c.cpu.mem (source (layout c.cpu) side + 192#64)).bytes
    exact (BlsG2Double.bytes_value _).symm
  have zeroP : firstZero c.cpu = pairZero (BlsG2Double.representative (initialPoint c.cpu false).z) :=
    congrArg pairZero (zero false)
  have zeroQ : secondZero c.cpu = pairZero (BlsG2Double.representative (initialPoint c.cpu true).z) :=
    congrArg pairZero (zero true)
  refine ⟨_,_,((((coreRun.append setupRun).append doubleRun).append identityRun).append emitRun).append returnRun,
    ⟨⟨core,doubled,restricted,entry,coreEvents,setupEvents,doubleEvents,identityEvents,emissionEvents,returnEvents,
      coreRoute,setupReplay,doubleRoute,doubleValue,selectedEntry,identityReplay,emitRoute,selected.returns,returnReplay,rfl⟩⟩,
    ⟨returnFacts,status,?_,?_⟩⟩
  · rw [outputMemory,selected.value]
    change select _ _ _ _ (pointValue tagged.mem (layout c.cpu).first) (pointValue tagged.mem (layout c.cpu).second)
      (pointValue tagged.mem (layout c.cpu).work) (pointValue tagged.mem (genericBase (layout c.cpu))) = _
    rw [pointP,pointQ,doubledPoint,generic,zeroP,zeroQ,trueRef]
    rfl
  · intro p away noOut
    rw [outputMemory,selected.frame p away noOut]
    exact earlyOutside p away

end Crypto.BlsG2Add.ARM64
