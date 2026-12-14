import Proofs.BlsFp12MulStandard.X86Public
import Proofs.BlsFp12MulStandard.X86Child

namespace Crypto.BlsFp12MulStandard.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView savedReg)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp6Mul (reduced)

open Crypto.BlsFp12Mul (fp6_bytes_agree)
open Crypto.BlsFp6Neg (readFp6)

structure Cursor {base : Val} (c : Invocation base) (now : Cpu) (offset : Nat) : Prop where
  pc : now.rip = c.cpu.rip + BitVec.ofNat 64 offset
  live : now.ms = none
  pointers : Pointers c.cpu now
  ctx : Context c.cpu now

def stageBudget (sites : List (Site × Nat)) : Nat :=
  (sites.map (fun stage => (arguments stage.1).length + 1 + childBound stage.1.operation)).sum

structure StagesResult {base : Val} (c : Invocation base) (first last : Cpu)
    (sites : List (Site × Nat)) (events : List Event) : Prop where
  path : Path c.cpu c.authority first events last
  flow : Flow (layout c.cpu) (sites.map Prod.fst) (byteView first.mem) (byteView last.mem)
  cursor : Cursor c last 233
  outside : ∀ p, ¬(layout c.cpu).child.Contains p → ¬((layout c.cpu).region .scratch).Contains p →
      ¬((layout c.cpu).region .sums).Contains p →
    ¬(outputArea c.cpu).Contains p → (byteView last.mem).cells p = (byteView first.mem).cells p

theorem confirmed_plan : stages.all (fun datum => supportedCall datum.1) = true := by decide +kernel

set_option maxRecDepth 18000 in
private theorem call_extents : stages.all (fun datum => decide (datum.2 + 5 ≤ byteLength selectedInstructions)) = true := by
  cases ‹FeatureProfile› with | mk f => cases f <;> decide +kernel

private theorem after_child {base : Val} {c : Invocation base} {s t : Cpu} {site : Site}
    {off : Nat} {events : List Event}
    (entry : Entered c.cpu s site off) (child : ChildResult c s t site events) (ctx : Context c.cpu s) :
    Cursor c t (off + 5) := by
  have stack : t.regs.get .rsp = ((layout c.cpu).base .scratch) := by
    rw [child.stack, entry.sp, BitVec.sub_add_cancel]
  exact ⟨child.returns.trans entry.continuation, child.live,
    ⟨(child.saved 1).trans entry.input, (child.saved 2).trans entry.other, (child.saved 0).trans entry.output, stack⟩, context_after_child ctx child⟩

private theorem child_outside {base : Val} (c : Invocation base) {s t : Cpu} {site : Site}
    {events : List Event} (child : ChildResult c s t site events)
    (p : Val) (noChild : ¬(layout c.cpu).child.Contains p) (noWork : ¬((layout c.cpu).region .scratch).Contains p)
    (noSums : ¬((layout c.cpu).region .sums).Contains p)
    (noOut : ¬(outputArea c.cpu).Contains p) : (byteView t.mem).cells p = (byteView s.mem).cells p := by
  apply child.step.outside p noChild
  intro hit
  have owns := field_inside (valid_layout c) site.destination.group site.destination.index p hit
  cases dest : site.destination with
  | scratch i => exact noWork (by simpa only [dest, Destination.group] using owns)
  | sums i => exact noSums (by simpa only [dest, Destination.group] using owns)
  | result i => exact noOut (by simpa only [outputArea, dest, Destination.group] using owns)

private theorem after_dispatch {base : Val} {c : Invocation base} {s : Cpu} {site : Site} {off : Nat}
    {events : List Event} (old : Context c.cpu s) (front : Dispatch c s site off events) :
    Context c.cpu (entered c.cpu s site off) :=
  old.advance (c := c) (fun p outside => call_outside front p (fun hit => outside (.inr (child_inside c p hit))))

set_option maxRecDepth 19000 in
set_option maxHeartbeats 11000000 in
theorem stages_pair {base : Val} (c d : Invocation base) (sameLayout : layout c.cpu = layout d.cpu)
    (sites : List (Site × Nat)) (start : Nat) {s t : Cpu} (written : List Destination)
    (left : Cursor c s start) (right : Cursor d t start)
    (canL : CanonicalMemory (layout c.cpu) (byteView s.mem) written)
    (canR : CanonicalMemory (layout d.cpu) (byteView t.mem) written)
    (included : ∀ datum ∈ sites, datum ∈ stages)
    (checked : checkStages start sites = true)
    (init : initialized written (sites.map Prod.fst) = true)
    (legal : sites.all (fun stage => supportedCall stage.1) = true) :
    ∃ outL outR events, events.length ≤ stageBudget sites ∧
      StagesResult c s outL sites events ∧ StagesResult d t outR sites events := by
  have samePC := c.pc.trans d.pc.symm
  induction sites generalizing start s t written with
  | nil =>
    have stop : start = 233 := beq_iff_eq.mp checked
    subst start
    exact ⟨s, t, [], Nat.zero_le _, ⟨.nil _, .nil _, left, fun _ _ _ _ _ => rfl⟩,
      ⟨.nil _, .nil _, right, fun _ _ _ _ _ => rfl⟩⟩
  | cons pair rest ih =>
    rcases pair with ⟨site, offset⟩
    have afterCheck := checked
    simp only [checkStages, Bool.and_eq_true] at afterCheck
    simp only [List.map_cons, initialized, Bool.and_eq_true] at init
    simp only [List.all_cons, Bool.and_eq_true] at legal
    have member := included (site, offset) List.mem_cons_self
    have fits := of_decide_eq_true (List.all_eq_true.mp call_extents (site, offset) member)
    obtain ⟨frontL, enterL⟩ := dispatch c left.pointers left.live left.pc member (left.ctx.mapped .wrapper) fits checked
    obtain ⟨frontR, enterR⟩ := dispatch d right.pointers right.live right.pc member (right.ctx.mapped .wrapper) fits checked
    have enterPc := left.pc.trans ((congrArg (· + BitVec.ofNat 64 start) samePC).trans right.pc.symm)
    have sharedSP : s.regs.get .rsp = t.regs.get .rsp := by rw [left.pointers.work, right.pointers.work, sameLayout]
    have frontEq := enterL.public_trace enterR enterPc sharedSP left.live right.live
    have desL := after_dispatch left.ctx enterL
    have desR := after_dispatch right.ctx enterR
    have callFrame (parent : Invocation base) {initState : Cpu} {entries}
        (entry : Dispatch parent initState site offset entries) (op : Operand) :
        coefficients (layout parent.cpu) (byteView (entered parent.cpu initState site offset).mem) op.group op.index =
          coefficients (layout parent.cpu) (byteView initState.mem) op.group op.index := by
      apply fp6_bytes_agree _ _ (field_valid (valid_layout parent) op.group op.index)
      intro p hit
      exact call_outside entry p (fun child => (valid_layout parent).childApart op.group p
        ⟨child, field_inside (valid_layout parent) op.group op.index p hit⟩)
    have inputL : Ready (layout c.cpu) (byteView (entered c.cpu s site offset).mem) site.operation := by
      have ok := Ready.of_initialized canL init.1.1.1 init.1.1.2
      exact ⟨(callFrame c enterL _).symm ▸ ok.first, fun p hit => (callFrame c enterL p).symm ▸ ok.second p hit⟩
    have inputR : Ready (layout d.cpu) (byteView (entered d.cpu t site offset).mem) site.operation := by
      have ok := Ready.of_initialized canR init.1.1.1 init.1.1.2
      exact ⟨(callFrame d enterR _).symm ▸ ok.first, fun p hit => (callFrame d enterR p).symm ▸ ok.second p hit⟩
    obtain ⟨u, v, nested, size, stepL, stepR⟩ := child_pair c d site enterL.child enterR.child desL desR
      member inputL inputR samePC sameLayout legal.1
    have flow (parent : Invocation base) {first after : Cpu} {events : List Event}
        (front : Dispatch parent first site offset events)
        (step : ChildResult parent (entered parent.cpu first site offset) after site nested) :
        Step (layout parent.cpu) site (byteView first.mem) (byteView after.mem) := by
      refine ⟨?_, fun p nc no => (step.step.outside p nc no).trans (call_outside front p nc)⟩
      have address : (read (layout parent.cpu) (byteView (entered parent.cpu first site offset).mem)) =
          read (layout parent.cpu) (byteView first.mem) := by
        funext a
        exact congrArg (fun v : BlsFp6Neg.Coefficients => BlsFp6Mul.toFp6 v.bytes) (callFrame parent front a)
      exact step.step.output.trans (congrArg (fun inputs => BlsFp6Mul.fromFp6 (site.operation.evaluate inputs)) address)
    have flowL := flow c enterL stepL
    have flowR := flow d enterR stepR
    obtain ⟨x, y, suffix, sizeTail, restL, restR⟩ := ih (offset + 5) (site.writes written)
      (after_child enterL.child stepL desL) (after_child enterR.child stepR desR) (canL.advance (valid_layout c) flowL) (canR.advance (valid_layout d) flowR)
      (fun datum hit => included datum (List.mem_cons_of_mem _ hit)) afterCheck.2 init.2 legal.2
    have build (call : Invocation base) {first mid : Cpu} {enterEvents : List Event}
        (front : Dispatch call first site offset enterEvents)
        (step : ChildResult call (entered call.cpu first site offset) mid site nested)
        (flowDone : Step (layout call.cpu) site (byteView first.mem) (byteView mid.mem))
        {out : Cpu} {events : List Event} (back : StagesResult call mid out rest events) :
        StagesResult call first out ((site, offset) :: rest) (enterEvents ++ (nested ++ events)) :=
      ⟨front.path.append (step.path.append back.path), .step flowDone back.flow, back.cursor,
        fun p nc nw ns no => (back.outside p nc nw ns no).trans ((child_outside call step p nc nw ns no).trans
          (call_outside front p nc))⟩
    refine ⟨x, y, frontL ++ (nested ++ suffix), ?_, build c enterL stepL flowL restL, ?_⟩
    · rw [List.length_append, List.length_append, enterL.event_count]
      simp only [stageBudget, List.map_cons, List.sum_cons] at sizeTail ⊢
      omega
    · rw [frontEq]
      exact build d enterR stepR flowR restR

end Crypto.BlsFp12MulStandard.X86_64
