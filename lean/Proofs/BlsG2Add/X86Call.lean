import Proofs.BlsG2Add.X86Core
import Proofs.BlsG2Add.X86DoubleHandoff
import Proofs.BlsG2Add.X86IdentityPath
import Proofs.BlsG2Add.X86Selected
import Proofs.BlsG2Add.X86Return
import Proofs.BlsG2Add.Output

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 8500000

namespace Crypto.BlsG2Add.X86_64

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG2Double (pointRegion pointValue readPoint point_value)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint words_agree)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (writeWords_outside read64_eq_of_cells)

structure CallResult {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  caller : BlsG1Double.X86_64.Returned c.cpu out out
  status : out.regs.get .rax = 0#64
  value : pointValue (byteView out.mem) (layout c.cpu).destination =
    reference (initialPoint c.cpu false) (initialPoint c.cpu true)
  outside : ∀ p, ¬(stackRegion c.cpu).Contains p → ¬(pointRegion (layout c.cpu).destination).Contains p →
    out.mem.read p = c.cpu.mem.read p

structure CallRoute {base : Val} (c : Invocation base) (out : Cpu) (events : List Event) : Prop where
  phases : ∃ core doubled, ∃ arithmetic doubling,
    CoreRoute c core arithmetic ∧ AtWrapper c core 1248 ∧ DoubleHandoff c core doubled doubling ∧
    IdentityBoth c doubled (testedBoth doubled) ∧ FillFacts c (testedBoth doubled) ∧
    out = execute release (selectionCPU 36 (preparedSelection (testedBoth doubled))) ∧
    events = (((((arithmetic ++ doubling) ++ identityEvents doubled) ++ selectorEvents fillCode (testedBoth doubled)) ++
      selectEvents (preparedSelection (testedBoth doubled)) 36) ++
      wrapperEvents release (selectionCPU 36 (preparedSelection (testedBoth doubled))))

private theorem local_path {base : Val} {c : Invocation base} {s t : Cpu} {events : List Event}
    (run : LinkedReplay (family base) c.authority s events t) : Path c.cpu c.authority s events t := by
  have qualified : LinkedReplay (family c.cpu.rip) c.authority s events t := by rw [c.pc]; exact run
  simpa only [List.append_nil] using (Path.localSegment qualified (Path.nil t))

private theorem input_same {base : Val} (c : Invocation base) {m n : Arm64.Memory}
    (side : Bool) (i : Fin 3) (same : ∀ p, ¬(stackRegion c.cpu).Contains p → m.cells p = n.cells p) :
    inputValue (layout c.cpu) m side i = inputValue (layout c.cpu) n side i := by
  unfold inputValue
  apply congrArg Crypto.BlsFp2Add.Coefficients.values
  apply BlsFp6Neg.fp2_bytes_agree _ _ (inputSlot_valid (layout_valid c) side i)
  intro p hit
  exact same p (fun stack => c.stackSource side p ⟨stack,inputSlot_inside (layout_valid c) side i p hit⟩)

private theorem point_read_same {m n : Arm64.Memory} {src : Val} (valid : (pointRegion src).Valid)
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

theorem double_entry_mem {base : Val} (c : Invocation base) {s : Cpu} (before : AtWrapper c s 1248) :
    (doubleEntered base s).mem = s.mem.writeSize .q (callSlot c.cpu).base (resume base 1255) := by
  obtain ⟨_,_,stack,mem,_,_⟩ := double_arguments s before.ready.live
  change (doubleReady s).mem.writeSize .q ((doubleReady s).regs.get .rsp-8#64) (base+1260#64) = _
  rw [stack,mem,before.ready.pointers.workspace,call_base]
  rfl

private theorem double_keeps_tail {base : Val} (c : Invocation base) {s out : Cpu} {events : List Event}
    (before : AtWrapper c s 1248) (double : DoubleHandoff c s out events) {off bytes : Nat}
    (after : 1632 ≤ off) (fits : off+bytes ≤ 2456) (positive : 0 < bytes)
    (p : Val) (here : (slice (stackRegion c.cpu) off bytes).Contains p) :
    (byteView out.mem).cells p = (byteView s.mem).cells p := by
  have awayStack : ¬(slice (stackRegion c.cpu) 480 856).Contains p :=
    fun hit => slices_disjoint _ 480 856 off bytes c.stackValid (by omega) fits (by decide) positive p ⟨hit,here⟩
  have awayOutput : ¬(pointRegion (layout c.cpu).work).Contains p := by
    rw [double_slice]
    exact fun hit => slices_disjoint _ 1344 288 off bytes c.stackValid after fits (by decide) positive p ⟨hit,here⟩
  have awaySpill : ¬(layout c.cpu).spill.Contains p := by
    rw [spill_slice]
    exact fun hit => slices_disjoint _ 1016 328 off bytes c.stackValid (by omega) fits (by decide) positive p ⟨hit,here⟩
  exact (congrArg (fun x => some (none,x)) (double.value.frame p awayStack awayOutput)).trans
    (call_outside c (double_entry_mem c before) p awaySpill)

attribute [local irreducible] testedBoth preparedSelection selectionCPU

theorem native_call {base : Val} (c : Invocation base) :
    ∃ out events, Path c.cpu c.authority c.cpu events out ∧ CallRoute c out events ∧ CallResult c out := by
  obtain ⟨core,steps,coreRun,coreRoute,computed⟩ := native_core c
  have canonical (i : Fin 3) : reduced (inputValue (layout c.cpu) (byteView core.mem) false i) := by
    rw [computed.inputs false i]
    exact c.canonicalInput false i
  obtain ⟨doubled,doubleEvents,doubleRun,double⟩ := handoff_double c computed.ready canonical
  obtain ⟨scanRun,scan⟩ := identity_both c double.ready
  let early := testedBoth doubled
  let t := preparedSelection early
  let selected := selectionCPU 36 t
  let out := execute release selected
  have headFrame (p : Val) (away : ¬(stackRegion c.cpu).Contains p) :
      (byteView (doubleEntered base core).mem).cells p = (byteView c.cpu.mem).cells p :=
    (call_outside c (double_entry_mem c computed.ready) p (fun h => away (spill_inside c p h))).trans
      (computed.outside p away)
  have doubleFrame (p : Val) (away : ¬(stackRegion c.cpu).Contains p) :
      (byteView doubled.mem).cells p = (byteView c.cpu.mem).cells p := by
    apply Eq.trans _ (headFrame p away)
    apply congrArg (fun b => some (none,b))
    apply double.value.frame p
    · exact fun hit => away (slice_inside _ _ _ c.stackValid (by change 1336 ≤ 2456; decide) (by decide) p hit)
    · rw [double_slice]
      exact fun hit => away (slice_inside _ _ _ c.stackValid (by change 1632 ≤ 2456; decide) (by decide) p hit)
  have inputFrame (p : Val) (away : ¬(stackRegion c.cpu).Contains p) :
      (byteView early.mem).cells p = (byteView c.cpu.mem).cells p :=
    (congrArg (fun m : Mem => (byteView m).cells p) scan.memory).trans (doubleFrame p away)
  have one : (readWords (byteView early.mem) (oneRegion base).base).value = 2^384%modulus := by
    have held := words_agree (byteView early.mem) (byteView c.cpu.mem) c.oneValid (fun p hit =>
      inputFrame p (fun stack => c.stackOne p ⟨stack,hit⟩))
    exact (congrArg BlsFpNeg.Words.value held).trans c.oneMatches
  have pMask : early.regs.get .r10 = mask (firstZero c.cpu) := by
    rw [show early.regs.get .r10 = _ from scan.firstMask,input_same c false 2 doubleFrame]
    rfl
  have qMask : early.regs.get .r11 = mask (secondZero c.cpu) := by
    rw [show early.regs.get .r11 = _ from scan.secondMask,input_same c true 2 doubleFrame]
    rfl
  have xMask := scan.xMask.trans (double.xMask.trans computed.xMask)
  have yMask := scan.yMask.trans (double.yMask.trans computed.yMask)
  have fill := fill_facts c scan.ready
  have fillRun := fill_replay c scan.ready fill
  have mapped := scan.ready.ready.placed.after (by rw [c.pc]; exact fillRun) c.codeRights
  obtain ⟨selectRun,emit⟩ := select_native c scan.ready fill mapped one _ _ _ _ pMask qMask xMask yMask
  have fillFrame (p : Val) (away : ¬(pointRegion (infinityAddress c.cpu)).Contains p) :
      (byteView t.mem).cells p = (byteView early.mem).cells p := by
    rw [show byteView t.mem = _ from fill.memory]
    exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ (infinity_valid c) p away)
  have composedFrame (p : Val) (away : ¬(stackRegion c.cpu).Contains p)
      (awayOut : ¬(pointRegion (layout c.cpu).destination).Contains p) :
      (byteView selected.mem).cells p = (byteView c.cpu.mem).cells p :=
    (emit.outside p awayOut).trans ((fillFrame p (fun hit => away (infinity_inside c p hit))).trans (inputFrame p away))
  have link : selected.mem.readSize .q (linkRegion c.cpu).base = c.cpu.mem.readSize .q (linkRegion c.cpu).base := by
    rw [byteView_read64,byteView_read64]
    apply read64_eq_of_cells
    intro j
    have hit := caller_region_contains_offset (linkRegion c.cpu) c.linkValid j.val j.isLt
    exact composedFrame _ (fun bad => c.stackLink _ ⟨bad,hit⟩) (fun bad => c.outLink _ ⟨bad,hit⟩)
  have saved (p : Val) (present : (savedArea c.cpu).Contains p) :
      selected.mem.read p = (Crypto.HMACSHA256.X86_64.pushedMemory c.cpu 6).read p := by
    have out : ¬(pointRegion (layout c.cpu).destination).Contains p :=
      fun h => c.stackOutput p ⟨saved_inside c p present,h⟩
    have inf : ¬(pointRegion (infinityAddress c.cpu)).Contains p := by
      rw [infinity_slice]
      exact fun h => slices_disjoint _ 1632 288 2408 48 c.stackValid (by decide) (by change 2456 ≤ 2456; decide)
        (by decide) (by decide) p ⟨h,present⟩
    exact (Crypto.BlsFp6Mul.X86_64.byte_from_cells
      ((emit.outside p out).trans ((fillFrame p inf).trans
        ((congrArg (fun m : Mem => (byteView m).cells p) scan.memory).trans
          (double_keeps_tail c computed.ready double (by decide) (by change 2456 ≤ 2456; decide)
            (by decide) p present))))).trans (computed.saved p present)
  obtain ⟨_,returnRun,returned,status,rfl⟩ := wrapper_release c emit.pc emit.placed ⟨emit.stack,emit.live,link,saved⟩
  have generic : pointValue (byteView t.mem) (genericBase (layout c.cpu)) = genericPoint c.cpu := by
    rw [← computed.generic]
    apply memory_point_agrees
    · rw [generic_slice]
      exact slice_valid _ _ _ c.stackValid (by change 2400 ≤ 2456; decide) (by decide)
    · intro p hit
      have away : ¬(pointRegion (infinityAddress c.cpu)).Contains p := by
        rw [infinity_slice]
        exact fun bad => slices_disjoint _ 1632 288 2112 288 c.stackValid (by decide)
          (by change 2400 ≤ 2456; decide) (by decide) (by decide) p ⟨bad,generic_slice c.cpu ▸ hit⟩
      exact (fillFrame p away).trans ((congrArg (fun m : Mem => (byteView m).cells p) scan.memory).trans
        (double_keeps_tail c computed.ready double (by decide) (by change 2400 ≤ 2456; decide)
          (by decide) p (generic_slice c.cpu ▸ hit)))
  have twice : pointValue (byteView t.mem) (layout c.cpu).work =
      BlsG2Double.reference (initialPoint c.cpu false) := by
    have hold : pointValue (byteView t.mem) (layout c.cpu).work = pointValue (byteView doubled.mem) (layout c.cpu).work := by
      apply memory_point_agrees
      · rw [double_slice]
        exact slice_valid _ _ _ c.stackValid (by change 1632 ≤ 2456; decide) (by decide)
      · intro p hit
        have away : ¬(pointRegion (infinityAddress c.cpu)).Contains p := by
          rw [infinity_slice]
          exact fun bad => slices_disjoint _ 1344 288 1632 288 c.stackValid (by decide)
            (by change 1920 ≤ 2456; decide) (by decide) (by decide) p ⟨double_slice c.cpu ▸ hit,bad⟩
        exact (fillFrame p away).trans (congrArg (fun m : Mem => (byteView m).cells p) scan.memory)
    rw [hold,double.value.value]
    apply congrArg BlsG2Double.reference
    apply point_read_same (c.sourceValid false)
    exact fun p hit => headFrame p (fun bad => c.stackSource false p ⟨bad,hit⟩)
  have sourcePoint (side : Bool) : pointValue (byteView t.mem) (source (layout c.cpu) side) =
      nativeCoordinates (initialPoint c.cpu side) := by
    rw [point_value]
    change nativeCoordinates (readPoint (byteView t.mem) (source (layout c.cpu) side)) = _
    apply congrArg nativeCoordinates
    apply point_read_same (c.sourceValid side)
    intro p hit
    exact (fillFrame p (fun h => c.stackSource side p ⟨infinity_inside c p h,hit⟩)).trans
      (inputFrame p (fun h => c.stackSource side p ⟨h,hit⟩))
  have equivalent := reference_selected (initialPoint c.cpu false) (initialPoint c.cpu true)
    (input_canonical _ _ false (c.canonicalInput false)) (input_canonical _ _ true (c.canonicalInput true))
  have zero (side : Bool) : input c.cpu side 2 = BlsG2Double.representative (initialPoint c.cpu side).z :=
    (BlsG2Double.bytes_value (BlsFp6Neg.readFp2 (byteView c.cpu.mem) (source (layout c.cpu) side+192#64))).symm
  have complete := (((((coreRun.append doubleRun).append (local_path scanRun)).append (local_path fillRun)).append
    (local_path selectRun)).append (local_path returnRun))
  have finalMem : out.mem = selected.mem := returned.memory
  refine ⟨out,_,complete,⟨core,doubled,steps,doubleEvents,coreRoute,computed.ready,double,scan,fill,rfl,rfl⟩,
    ⟨⟨returned.pc,returned.stack,returned.saved,returned.live,rfl⟩,status,?_,?_⟩⟩
  · rw [finalMem,emit.value,show pointValue (byteView t.mem) (layout c.cpu).first = _ from sourcePoint false,
      show pointValue (byteView t.mem) (layout c.cpu).second = _ from sourcePoint true,twice,generic,
      show firstZero c.cpu = _ from congrArg pairZero (zero false),
      show secondZero c.cpu = _ from congrArg pairZero (zero true),equivalent]
    rfl
  · intro p away noOut
    rw [finalMem]
    exact Crypto.BlsFp6Mul.X86_64.byte_from_cells (composedFrame p away noOut)

end Crypto.BlsG2Add.X86_64
