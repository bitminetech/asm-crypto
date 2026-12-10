import Proofs.BlsG1Add.ARMStandardSelectResources
import Proofs.BlsG1Add.ARMStandardSelectorEmit

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 8000000

namespace Crypto.BlsG1Add.Standard.ARM64

open Crypto.BlsG1Add
open Crypto.BlsG1Add.ARM64
open Arm64 (State)
open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.Poly1305 (Word)
open Crypto.BlsG1Double (pointRegion pointValue coordinates decode)
open Crypto.BlsFp6Mul (fromFp)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Mul (fieldRegion fieldValue read_field_agree)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

theorem point_agrees (a b : Arm64.Memory) (p : Word) (valid : (pointRegion p).Valid)
    (same : ∀ x, (pointRegion p).Contains x → a.cells x = b.cells x) :
    pointValue a p = pointValue b p := by
  have field (i : Fin 3) : fieldValue a (p+BitVec.ofNat 64 (48*(Fin.val i))) =
      fieldValue b (p+BitVec.ofNat 64 (48*(Fin.val i))) := by
    have bound : 48*(Fin.val i)+48 ≤ 144 := by have := i.isLt; omega
    apply congrArg Crypto.BlsFpNeg.Words.value
    apply read_field_agree _ (slice_valid _ _ _ valid bound (by decide))
    intro x hit
    exact same x (slice_inside _ _ _ valid bound (by decide) x hit)
  have low := field 0
  change fieldValue a (p+0#64) = fieldValue b (p+0#64) at low
  rw [BitVec.add_zero] at low
  exact Prod.ext low (Prod.ext (field 1) (field 2))

structure SelectorInputs (s : State) (p q : BlsG1Neg.Point) : Prop where
  first : pointValue s.mem (s.readReg64 .x0) = coordinates (decode p)
  second : pointValue s.mem (s.readReg64 .x1) = coordinates (decode q)
  generic : pointValue s.mem (s.readReg64 .x3+576#64) = coordinates (polynomial (decode p) (decode q))
  doubled : pointValue s.mem (s.readReg64 .x3+288#64) = coordinates (decode p).double
  u1 : readInfluence s (s.readReg64 .x3+96#64) = fromFp (project (decode p) (decode q)).u1
  u2 : readInfluence s (s.readReg64 .x3+144#64) = fromFp (project (decode p) (decode q)).u2
  s1 : readInfluence s (s.readReg64 .x3+192#64) = fromFp (project (decode p) (decode q)).s1
  s2 : readInfluence s (s.readReg64 .x3+240#64) = fromFp (project (decode p) (decode q)).s2

theorem selector_values {base : Word} (c : Invocation base) {s : State}
    (ready : AtSelector base c.cpu s 8) (a : SelectorPrepared s (predicates s) (readyLoop s))
    (f : PredicateFacts s (predicates s)) {p q : BlsG1Neg.Point} (inputs : SelectorInputs s p q) :
    SelectorValues (readyLoop s) p q := by
  let after := readyLoop s
  have avoids (off : Nat) (low : 144 ≤ off) (high : off+144 ≤ 720) :
      (pointRegion ((layout c.cpu).work)).Disjoint (pointRegion ((layout c.cpu).work+BitVec.ofNat 64 off)) := by
    have head := point_slice c.cpu 0
    simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at head
    rw [head, point_slice]
    exact slices_disjoint _ _ _ _ _ c.stackValid (by omega) (by change _ ≤ 1424; omega) (by decide) (by decide)
  have preservedInput (second : Bool) :
      pointValue after.mem (source (layout c.cpu) second) = pointValue s.mem (source (layout c.cpu) second) := by
    apply point_agrees _ _ _ (c.sourceValid second)
    intro x member
    apply a.frame
    intro wrote
    rw [ready.args.work] at wrote
    exact c.stackSource second x ⟨point_inside c 0 (by decide) x (by simpa using wrote), member⟩
  have preservedWork (off : Nat) (low : 144 ≤ off) (high : off+144 ≤ 720) :
      pointValue after.mem ((layout c.cpu).work+BitVec.ofNat 64 off) =
        pointValue s.mem ((layout c.cpu).work+BitVec.ofNat 64 off) := by
    apply point_agrees _ _ _ (point_valid c off high)
    intro x data
    apply a.frame
    intro gone
    rw [ready.args.work] at gone
    exact avoids off low high x ⟨gone, data⟩
  have mask4 : after.readReg64 .x4 = (predicates s).readReg64 .x4 := a.masks 4#5 (by decide) (by decide)
  have mask5 : after.readReg64 .x5 = (predicates s).readReg64 .x5 := a.masks 5#5 (by decide) (by decide)
  have mask6 : after.readReg64 .x6 = (predicates s).readReg64 .x6 := a.masks 6#5 (by decide) (by decide)
  have mask7 : after.readReg64 .x7 = (predicates s).readReg64 .x7 := a.masks 7#5 (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, a.constant, ?_, ?_, ?_, ?_⟩
  · change pointValue after.mem (originalFirst after) = _
    rw [a.first, ready.args.first]
    apply (preservedInput false).trans
    change pointValue s.mem (layout c.cpu).first = _
    simpa only [ready.args.first] using inputs.first
  · change pointValue after.mem (originalSecond after) = _
    rw [a.second, ready.args.second]
    apply (preservedInput true).trans
    change pointValue s.mem (layout c.cpu).second = _
    simpa only [ready.args.second] using inputs.second
  · change pointValue after.mem (generalCandidate after) = _
    rw [a.generic, ready.args.work]
    exact (preservedWork 576 (by decide) (by decide)).trans (ready.args.work ▸ inputs.generic)
  · change pointValue after.mem (doubleCandidate after) = _
    rw [a.doubled, ready.args.work]
    exact (preservedWork 288 (by decide) (by decide)).trans (ready.args.work ▸ inputs.doubled)
  · rw [mask7, f.firstInfinity]
    have x := congrArg Prod.snd inputs.first
    exact congrArg boolWord (congrArg (· == 0) (congrArg Prod.snd x))
  · rw [mask6, f.secondInfinity]
    have x := congrArg Prod.snd inputs.second
    exact congrArg boolWord (congrArg (· == 0) (congrArg Prod.snd x))
  · rw [mask5, f.sameU, inputs.u1, inputs.u2]
  · rw [mask4, f.sameS, inputs.s1, inputs.s2]

structure SelectorFinished {base : Word} (c : Invocation base) (start out : State)
    (p q : BlsG1Neg.Point) : Prop where
  value : pointValue out.mem ((layout c.cpu).work+576#64) = reference p q
  stack : out.sp = (layout c.cpu).work
  ret : out.pc = base+536#64
  status : out.readReg64 .x0 = 0#64
  output : out.readReg64 .x21 = (layout c.cpu).destination
  live : out.status = .Running
  frame : ∀ x, ¬(pointRegion ((layout c.cpu).work+576#64)).Contains x →
    ¬(pointRegion (layout c.cpu).work).Contains x → out.mem.cells x = start.mem.cells x

structure SelectorTranscript (base : Word) (s : State) (events : List InstructionObservation) : Prop where
  reads : PredicateRights s
  fill : FillRights (poolEntry s)
  prepared : SelectorPrepared s (predicates s) (readyLoop s)
  grants : SelectionRights (readyLoop s)
  stages : ∃ setup loop tail,
    PrepareTranscript base s setup ∧
    loop = loopTrace (readyLoop s) 9 ∧
    tail = Crypto.HMACSHA256.ARM64.decodedEvents selectorReturnCode (selectLoop (readyLoop s) 9) ∧
    events = setup ++ (loop ++ tail)

theorem run_selector {base : Word} (c : Invocation base) {s : State}
    (ready : AtSelector base c.cpu s 8) {p q : BlsG1Neg.Point} (inputs : SelectorInputs s p q)
    (one : (readWords s.mem (onePool base).base).value = 2^384%modulus) :
    ∃ events, FamilyPath base s events (selectorOutput (readyLoop s)) ∧
      SelectorFinished c s (selectorOutput (readyLoop s)) p q ∧ SelectorTranscript base s events := by
  have rights := predicate_rights c ready
  have flags := predicate_facts s rights
  have fill := fill_rights c ready flags
  have place := fill_placement c ready flags
  have entry : s.pc = selectorBase base+8#64 := ready.pc
  have oneLoaded : (readWords (poolEntry s).mem (poolPtr (poolEntry s))).value = 2^384%modulus := by
    rwa [place.1, place.2.2]
  obtain ⟨setup, pre, transcript, a⟩ :=
    run_preparation rights fill oneLoaded entry ready.live (ready.code .selector)
  have addr : (readyLoop s).pc = selectorBase base + 384#64 := by rw [a.pc,entry,BitVec.add_assoc]; rfl
  have started := loop_rights_invocation c ready pre a
  have live := a.live.trans ready.live
  obtain ⟨loop, tail, emit, exactLoop, exactTail, b⟩ :=
    emit_selector started (pre.keeps_code (ready.code .selector)) live addr a.counter
  have out0 := a.dst.trans ready.args.dst
  have outVal := emitted_value b p q (selector_values c ready a flags inputs)
  rw [out0] at outVal
  refine ⟨_, pre.append emit, ⟨outVal, b.sp.trans (a.sp.trans ready.sp),
    b.ret.trans (a.lr.trans ready.lr),b.status,
    ((selector_body_frame s rights).regs 21#5 (by decide)).trans ready.args.output,b.live, ?_⟩, ⟨rights, fill, a, started, _, _, _, transcript, exactLoop, exactTail, rfl⟩⟩
  intro x out work
  exact (b.frame x (out0 ▸ out)).trans (a.frame x (ready.args.work ▸ work))

end Crypto.BlsG1Add.Standard.ARM64
