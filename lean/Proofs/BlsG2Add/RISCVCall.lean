import Proofs.BlsG2Add.RISCVCore
import Proofs.BlsG2Add.RISCVSelected
import Proofs.BlsG2Add.RISCVIdentityBoth
import Proofs.BlsG2Add.RISCVReturn

set_option autoImplicit false
set_option maxRecDepth 21500
set_option maxHeartbeats 7500000

namespace Crypto.BlsG2Add.RISCV64

open Crypto.RISCV64 (CPU Addr Access Memory)
open Crypto.Baseline (Region)
open Crypto.BlsG2Double (pointRegion pointValue readPoint point_value)
open Crypto.BlsG2Double.RISCV64 (loopEvents)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint words_agree)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.AES128CTR.RISCV64 (observations)

structure CallResult {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  caller : ReturnFacts c.cpu out
  status : out.reg 10#5 = 0#64
  value : pointValue out.mem (layout c.cpu).destination =
    reference (initialPoint c.cpu false) (initialPoint c.cpu true)
  outside : ∀ p, ¬(stackRegion c.cpu).Contains p → ¬(pointRegion (layout c.cpu).destination).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

structure CallRoute {base : Addr} (c : Invocation base) (out : CPU) (events : List (List Access)) : Prop where
  phases : ∃ core doubled, ∃ stages doubleEvents,
    CoreRoute c core stages ∧ AtWrapper c.cpu core 450 ∧ DoubleHandoff c core (enteredDouble core) doubled doubleEvents ∧
    IdentityBoth c doubled (testedBoth doubled) ∧
    Filled c (testedBoth doubled) (preparedSelection (testedBoth doubled)) ∧
    out = finished (selectedCPU (preparedSelection (testedBoth doubled))) ∧
    events = (((((stages ++ doubleEvents) ++
      (identityEvents doubled 9 22 ++ identityEvents (testedFirst doubled) 18 23)) ++
      fillEvents (testedBoth doubled)) ++ loopEvents selectCycle (preparedSelection (testedBoth doubled)) 36) ++
      observations (aesOps release) (selectedCPU (preparedSelection (testedBoth doubled))))

private theorem input_same {base : Addr} (c : Invocation base) {m n : Memory} (side : Bool) (i : Fin 3)
    (same : ∀ p, ¬(stackRegion c.cpu).Contains p → m.cells p = n.cells p) :
    inputValue (layout c.cpu) m side i = inputValue (layout c.cpu) n side i := by
  unfold inputValue
  apply congrArg Crypto.BlsFp2Add.Coefficients.values
  apply BlsFp6Neg.fp2_bytes_agree _ _ (inputSlot_valid (layout_valid c) side i)
  intro p hit
  exact same p (fun stack => c.stackSource side p ⟨stack,inputSlot_inside (layout_valid c) side i p hit⟩)

private theorem memory_point_agrees {start out : Memory} {src : Addr} (valid : (pointRegion src).Valid)
    (same : ∀ p, (pointRegion src).Contains p → out.cells p = start.cells p) :
    pointValue out src = pointValue start src := by
  apply point_agrees
  intro i
  unfold wordAt
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact same _ (caller_region_contains_offset _ valid _ (by
    change (8 * i.val+j.val : Nat) < 288
    have := i.isLt
    have := j.isLt
    omega))

private theorem point_read_same {m n : Memory} {src : Addr} (valid : (pointRegion src).Valid)
    (same : ∀ p, (pointRegion src).Contains p → m.cells p = n.cells p) :
    readPoint m src = readPoint n src := by
  have component (off : Nat) (fit : off+96 ≤ 288) :
      BlsFp6Neg.readFp2 m (src+BitVec.ofNat 64 off) = BlsFp6Neg.readFp2 n (src+BitVec.ofNat 64 off) := by
    have region := slice_valid _ off 96 valid fit (by decide)
    apply BlsFp6Neg.fp2_bytes_agree _ _ region
    intro p hp
    exact same p (slice_inside _ _ _ valid fit (by decide) p hp)
  have hx := component 0 (by decide)
  have hy := component 96 (by decide)
  have hz := component 192 (by decide)
  change BlsFp6Neg.readFp2 m (src+0#64) = BlsFp6Neg.readFp2 n (src+0#64) at hx
  simp only [BitVec.add_zero] at hx
  unfold readPoint
  rw [hx,hy,hz]

private theorem keep_double_tail {base : Addr} (c : Invocation base) {core out : CPU} {events : List (List Access)}
    (double : DoubleHandoff c core (enteredDouble core) out events) {off count : Nat}
    (past : 1744 ≤ off) (fits : off+count ≤ 2624) (positive : 0 < count)
    (p : Addr) (hit : (slice (stackRegion c.cpu) off count).Contains p) : out.mem.cells p = core.mem.cells p := by
  have awayStack : ¬(BlsG2Double.RISCV64.stackRegion (enteredDouble core)).Contains p := by
    rw [double_stack double.callee]
    exact fun bad => slices_disjoint _ 656 800 off count c.stackValid (by omega) fits (by decide) positive p ⟨bad,hit⟩
  have awayDst : ¬(doubleRegion c.cpu).Contains p := by
    rw [double_output_slice]
    exact fun bad => slices_disjoint _ 1456 288 off count c.stackValid past fits (by decide) positive p ⟨bad,hit⟩
  exact (double.point.outside p awayStack awayDst).trans
    (congrArg (fun m : Memory => m.cells p) double.entryMemory)

attribute [local irreducible] enteredDouble testedBoth preparedSelection selectedCPU

theorem native_call {base : Addr} (c : Invocation base) :
    ∃ out events, Path c.cpu c.cpu events out ∧ CallRoute c out events ∧ CallResult c out := by
  obtain ⟨core,coreEvents,coreRun,route,computed⟩ := native_core c
  have valid (i : Fin 3) : reduced (inputValue (layout c.cpu) core.mem false i) := by
    rw [computed.inputs false i]
    exact c.canonical false i
  obtain ⟨doubled,doubleEvents,doubleRun,double⟩ := handoff_double c computed.located valid
  obtain ⟨tagRun,tag⟩ := identity_both c double.ready
  let early := testedBoth doubled
  have doubleOutside (p : Addr) (away : ¬(stackRegion c.cpu).Contains p) :
      doubled.mem.cells p = c.cpu.mem.cells p := by
    have awayStack : ¬(BlsG2Double.RISCV64.stackRegion (enteredDouble core)).Contains p := by
      rw [double_stack double.callee]
      exact fun bad => away (slice_inside _ _ _ c.stackValid (by change 1456 ≤ 2624; decide) (by decide) p bad)
    have awayDst : ¬(doubleRegion c.cpu).Contains p := by
      rw [double_output_slice]
      exact fun bad => away (slice_inside _ _ _ c.stackValid (by change 1744 ≤ 2624; decide) (by decide) p bad)
    exact (double.point.outside p awayStack awayDst).trans
      ((congrArg (fun m : Memory => m.cells p) double.entryMemory).trans (computed.outside p away))
  have earlyOutside (p : Addr) (away : ¬(stackRegion c.cpu).Contains p) : early.mem.cells p = c.cpu.mem.cells p :=
    (congrArg (fun m : Memory => m.cells p) tag.memory).trans (doubleOutside p away)
  have one : (readWords early.mem (oneRegion c.cpu).base).value = 2^384%modulus := by
    have preserved := words_agree early.mem c.cpu.mem c.oneValid (fun p hit =>
      earlyOutside p (fun stack => c.stackOne p ⟨stack,hit⟩))
    exact (congrArg BlsFpNeg.Words.value preserved).trans c.oneMatches
  have pMask : early.reg 22#5 = mask (firstZero c.cpu) := by
    rw [show early.reg 22#5 = _ from tag.firstMask,input_same c false 2 doubleOutside]
    rfl
  have qMask : early.reg 23#5 = mask (secondZero c.cpu) := by
    rw [show early.reg 23#5 = _ from tag.secondMask,input_same c true 2 doubleOutside]
    rfl
  have mx := tag.xMask.trans (double.xMask.trans computed.xMask)
  have my := tag.yMask.trans (double.yMask.trans computed.yMask)
  let toSelect := preparedSelection early
  obtain ⟨fillRun,fill⟩ := fill_native c tag.ready one
  obtain ⟨selectRun,selected⟩ := select_native c fill _ _ _ _ pMask qMask mx my
  let preReturn := selectedCPU toSelect
  let out := finished preReturn
  have keepSaved (p : Addr) (hit : (savedArea c.cpu).Contains p) : preReturn.mem.cells p = (savedMemory c.cpu).cells p := by
    have awayOut : ¬(pointRegion (layout c.cpu).destination).Contains p :=
      fun bad => c.stackOutput p ⟨saved_inside c p hit,bad⟩
    have awayFill : ¬(pointRegion (infinityAddr c.cpu)).Contains p := by
      rw [infinity_slice]
      exact fun bad => slices_disjoint _ 1744 288 2512 112 c.stackValid
        (by decide) (by change 2624 ≤ 2624; decide) (by decide) (by decide) p ⟨bad,hit⟩
    exact (selected.outside p awayOut).trans ((fill.outside p awayFill).trans
      ((congrArg (fun m : Memory => m.cells p) tag.memory).trans
        ((keep_double_tail c double (by decide) (by change 2624 ≤ 2624; decide) (by decide) p hit).trans (computed.saved p hit))))
  obtain ⟨returned,outMemory,status⟩ := return_facts c selected.stack keepSaved
  have returnRun : Path c.cpu preReturn (observations (aesOps release) preReturn) out :=
    fragment_path (selectRun.keeps_placed fill.ready.placed) selected.pc exact_local_sites.2.2.2.2.2.2.2.2.2.2
      (return_grants c selected.stack (fun a h => selectRun.keeps_grant a (fill.ready.grants a h)))
  have generic : pointValue toSelect.mem (genericBase (layout c.cpu)) = genericPoint c.cpu := by
    rw [← computed.generic]
    have region := slice_valid (stackRegion c.cpu) 2224 288 c.stackValid (by change 2512 ≤ 2624; decide) (by decide)
    apply memory_point_agrees (generic_slice c.cpu ▸ region)
    intro p hit
    have apart : ¬(pointRegion (infinityAddr c.cpu)).Contains p := by
      rw [infinity_slice]
      exact fun bad => slices_disjoint _ 1744 288 2224 288 c.stackValid (by decide)
        (by change 2512 ≤ 2624; decide) (by decide) (by decide) p ⟨bad,generic_slice c.cpu ▸ hit⟩
    exact (fill.outside p apart).trans ((congrArg (fun m : Memory => m.cells p) tag.memory).trans
      (keep_double_tail c double (by decide) (by change 2512 ≤ 2624; decide) (by decide) p (generic_slice c.cpu ▸ hit)))
  have doubledPoint : pointValue toSelect.mem (layout c.cpu).work =
      BlsG2Double.reference (initialPoint c.cpu false) := by
    have region := slice_valid (stackRegion c.cpu) 1456 288 c.stackValid (by change 1744 ≤ 2624; decide) (by decide)
    have stable : pointValue toSelect.mem (layout c.cpu).work = pointValue doubled.mem (layout c.cpu).work := by
      have validDouble : (doubleRegion c.cpu).Valid := (double_output_slice c.cpu).symm ▸ region
      apply memory_point_agrees validDouble
      intro p hit
      have apart : ¬(pointRegion (infinityAddr c.cpu)).Contains p := by
        rw [infinity_slice]
        exact fun bad => slices_disjoint _ 1456 288 1744 288 c.stackValid (by decide)
          (by change 2032 ≤ 2624; decide) (by decide) (by decide) p ⟨double_output_slice c.cpu ▸ hit,bad⟩
      exact (fill.outside p apart).trans (congrArg (fun m : Memory => m.cells p) tag.memory)
    rw [stable,double.point.result,double.entryMemory]
    apply congrArg BlsG2Double.reference
    apply point_read_same (c.sourceValid false)
    exact fun p hit => computed.outside p (fun bad => c.stackSource false p ⟨bad,hit⟩)
  have sourcePoint (side : Bool) : pointValue toSelect.mem (source (layout c.cpu) side) =
      nativeCoordinates (initialPoint c.cpu side) := by
    rw [point_value]
    change nativeCoordinates (readPoint toSelect.mem (source (layout c.cpu) side)) = _
    apply congrArg nativeCoordinates
    apply point_read_same (c.sourceValid side)
    intro p hit
    exact (fill.outside p (fun bad => c.stackSource side p ⟨infinity_inside c p bad,hit⟩)).trans
      (earlyOutside p (fun bad => c.stackSource side p ⟨bad,hit⟩))
  have zero (side : Bool) : input c.cpu side 2 = BlsG2Double.representative (initialPoint c.cpu side).z := by
    change (BlsFp6Neg.readFp2 c.cpu.mem (source (layout c.cpu) side+192#64)).values =
      BlsG2Double.representative (BlsFp6Neg.readFp2 c.cpu.mem (source (layout c.cpu) side+192#64)).bytes
    exact (BlsG2Double.bytes_value _).symm
  have trueRef := reference_selected (initialPoint c.cpu false) (initialPoint c.cpu true)
    (input_canonical _ _ false (c.canonical false)) (input_canonical _ _ true (c.canonical true))
  refine ⟨out,_,(((((coreRun.append doubleRun).append tagRun).append fillRun).append selectRun).append returnRun),
    ⟨core,doubled,coreEvents,doubleEvents,route,computed.located,double,tag,fill,rfl,rfl⟩,
    ⟨returned,status,?_,?_⟩⟩
  · rw [show out.mem = preReturn.mem from outMemory,selected.value,
      show pointValue toSelect.mem (layout c.cpu).first = _ from sourcePoint false,
      show pointValue toSelect.mem (layout c.cpu).second = _ from sourcePoint true,
      doubledPoint,generic,show firstZero c.cpu = _ from congrArg pairZero (zero false),
      show secondZero c.cpu = _ from congrArg pairZero (zero true),trueRef]
    rfl
  · intro p away noOutput
    rw [show out.mem = preReturn.mem from outMemory,selected.outside p noOutput]
    exact (fill.outside p (fun hit => away (infinity_inside c p hit))).trans (earlyOutside p away)

end Crypto.BlsG2Add.RISCV64
