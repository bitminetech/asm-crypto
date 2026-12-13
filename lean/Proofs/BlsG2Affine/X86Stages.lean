import Proofs.BlsG2Affine.Canonical
import Proofs.BlsG2Affine.X86Public
import Proofs.BlsG2Affine.X86InverseStage

namespace Crypto.BlsG2Affine.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView savedReg)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp6Mul (reduced)

def supported (site : Site) : Bool :=
  decide (site.output.buffer ≠ .input) &&
    (decide (site.operation.firstInput.buffer ≠ .output) &&
     site.operation.secondInput.all (fun a => decide (a.buffer ≠ .output)) &&
     (match site.operation with
      | .inverse _ => site == inverseSite
      | .square _ => decide (site.output.buffer ≠ .output)
      | .multiply .. => true))

theorem supported_writable {site : Site} (h : supported site = true) :
    site.output.buffer ≠ .input := by
  rw [supported, Bool.and_eq_true] at h
  exact of_decide_eq_true h.1

structure Ready (l : Layout) (m : Mem) (site : Site) : Prop where
  first : reduced (read l m site.operation.firstInput)
  second : ∀ b, site.operation.secondInput = some b → reduced (read l m b)

theorem Ready.from_memory {l : Layout} {m : Mem} {written : List Operand} {site : Site}
    (values : ReducedMemory (read l) m written)
    (first : site.operation.firstInput.initialized written = true)
    (second : site.operation.secondInput.all (Operand.initialized written) = true) :
    Ready l m site :=
  ⟨values.ready site.operation.firstInput first, fun b present =>
    values.ready b (by simpa only [present, Option.all_some] using second)⟩

def ChildPair (bound : Operation → Nat) : Prop :=
  ∀ {base : Val} (c d : Invocation base) (site : Site) {off : Nat} {s t : Cpu},
    Entered c.cpu s site off → Entered d.cpu t site off → Context c.cpu s → Context d.cpu t →
    Ready (layout c.cpu) s.mem site → Ready (layout d.cpu) t.mem site →
    c.cpu.rip = d.cpu.rip → layout c.cpu = layout d.cpu → (site, off) ∈ stages → supported site = true →
    ∃ outL outR trace, trace.length ≤ bound site.operation ∧
      ChildResult c s outL site trace ∧ ChildResult d t outR site trace

structure Cursor {base : Val} (c : Invocation base) (now : Cpu) (offset : Nat) : Prop where
  pc : now.rip = c.cpu.rip + BitVec.ofNat 64 offset
  live : now.ms = none
  pointers : Pointers c.cpu now
  ctx : Context c.cpu now

def stageBudget (bound : Operation → Nat) (sites : List (Site × Nat)) : Nat :=
  (sites.map (fun stage => (arguments stage.1).length + 1 + bound stage.1.operation)).sum

structure StagesResult {base : Val} (c : Invocation base) (first last : Cpu)
    (sites : List (Site × Nat)) (events : List Event) : Prop where
  path : Path c.cpu c.authority first events last
  flow : Flow (read (layout c.cpu)) (sites.map Prod.fst) first.mem last.mem
  cursor : Cursor c last 179
  outside : ∀ p, ¬(layout c.cpu).child.Contains p → ¬((layout c.cpu).region .temporary).Contains p →
    ¬(outputArea c.cpu).Contains p → (byteView last.mem).cells p = (byteView first.mem).cells p

theorem confirmed_plan : stages.all (fun datum => supported datum.1) = true := by decide +kernel

set_option maxRecDepth 18000 in
private theorem call_extents : stages.all (fun datum => decide (datum.2 + 5 ≤ byteLength x86Instructions)) = true := by
  decide +kernel

private theorem after_child {base : Val} {c : Invocation base} {s t : Cpu} {site : Site}
    {off : Nat} {events : List Event}
    (entry : Entered c.cpu s site off) (child : ChildResult c s t site events) :
    Cursor c t (off + 5 + afterBytes site) := by
  have stack : t.regs.get .rsp = (layout c.cpu).workBase := by
    rw [child.stack, entry.sp, BitVec.sub_add_cancel]
  exact ⟨by rw [child.returns, entry.continuation]; simp only [resume, BitVec.ofNat_add, BitVec.add_assoc], child.live,
    ⟨(child.kept 1).trans entry.input, (child.kept 0).trans entry.output, stack⟩, child.context⟩

private theorem child_outside {base : Val} (c : Invocation base) {s t : Cpu} {site : Site}
    {events : List Event} (child : ChildResult c s t site events)
    (writable : site.output.buffer ≠ .input)
    (p : Val) (noChild : ¬(layout c.cpu).child.Contains p) (noWork : ¬((layout c.cpu).region .temporary).Contains p)
    (noOut : ¬(outputArea c.cpu).Contains p) : (byteView t.mem).cells p = (byteView s.mem).cells p := by
  have away (op : Operand) (notInput : op.buffer ≠ .input) : ¬(op.area (layout c.cpu)).Contains p := by
    intro hit
    have owns := Operand.inside (valid_layout c) hit
    cases order : op.buffer
    · exact notInput order
    · exact noWork (order ▸ owns)
    · exact noOut (by simpa only [outputArea, order] using owns)
  exact child.outside p noChild (away _ writable) (away _ (site.destination_noninput writable))

private theorem after_dispatch {base : Val} {c : Invocation base} {s : Cpu} {site : Site} {off : Nat}
    {events : List Event} (old : Context c.cpu s) (front : Dispatch c s site off events) :
    Context c.cpu (entered c.cpu s site off) :=
  old.advance (c := c) (fun p outside => call_outside front p (fun hit => outside (.inr (child_inside c p hit))))

set_option maxRecDepth 19000 in
set_option maxHeartbeats 11000000 in
theorem stages_pair (bound : Operation → Nat) (exactChild : ChildPair bound)
    {base : Val} (c d : Invocation base) (sameLayout : layout c.cpu = layout d.cpu)
    (sites : List (Site × Nat)) (start : Nat) {s t : Cpu} (written : List Operand)
    (left : Cursor c s start) (right : Cursor d t start)
    (canL : ReducedMemory (read (layout c.cpu)) s.mem written)
    (canR : ReducedMemory (read (layout d.cpu)) t.mem written)
    (included : ∀ datum ∈ sites, datum ∈ stages)
    (checked : checkStages start sites = true)
    (init : initialized written (sites.map Prod.fst) = true)
    (legal : sites.all (fun stage => supported stage.1) = true) :
    ∃ outL outR events, events.length ≤ stageBudget bound sites ∧
      StagesResult c s outL sites events ∧ StagesResult d t outR sites events := by
  have samePC := c.pc.trans d.pc.symm
  induction sites generalizing start s t written with
  | nil =>
    have stop : start = 179 := beq_iff_eq.mp checked
    subst start
    exact ⟨s, t, [], Nat.zero_le _, ⟨.nil _, .nil _, left, fun _ _ _ _ => rfl⟩,
      ⟨.nil _, .nil _, right, fun _ _ _ _ => rfl⟩⟩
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
        read (layout parent.cpu) (entered parent.cpu initState site offset).mem op = read (layout parent.cpu) initState.mem op := by
      apply read_agree (valid_layout parent)
      intro p hit
      exact call_outside entry p (op.outsideChild (valid_layout parent) hit)
    have inputL : Ready (layout c.cpu) (entered c.cpu s site offset).mem site := by
      have ok := Ready.from_memory canL init.1.1 init.1.2
      exact ⟨(callFrame c enterL _).symm ▸ ok.first, fun p hit => (callFrame c enterL p).symm ▸ ok.second p hit⟩
    have inputR : Ready (layout d.cpu) (entered d.cpu t site offset).mem site := by
      have ok := Ready.from_memory canR init.1.1 init.1.2
      exact ⟨(callFrame d enterR _).symm ▸ ok.first, fun p hit => (callFrame d enterR p).symm ▸ ok.second p hit⟩
    obtain ⟨u, v, nested, size, stepL, stepR⟩ := exactChild c d site enterL.child enterR.child desL desR
      inputL inputR samePC sameLayout member legal.1
    have flow (parent : Invocation base) {first after : Cpu} {events : List Event}
        (front : Dispatch parent first site offset events)
        (step : ChildResult parent (entered parent.cpu first site offset) after site nested) :
        Step (read (layout parent.cpu)) site first.mem after.mem := by
      have address : (fun a => read (layout parent.cpu) (entered parent.cpu first site offset).mem a) =
          fun a => read (layout parent.cpu) first.mem a := funext (callFrame parent front)
      have evaluated := congrArg (fun inputs => site.operation.evaluate inputs) address
      exact ⟨step.step.value.trans evaluated, step.step.scratch.trans evaluated,
        fun a apart scratch => (step.step.keeps a apart scratch).trans (callFrame parent front a)⟩
    have writable := supported_writable legal.1
    have flowL := flow c enterL stepL
    have flowR := flow d enterR stepR
    obtain ⟨x, y, suffix, sizeTail, restL, restR⟩ := ih (offset + 5 + afterBytes site) (site.output :: written)
      (after_child enterL.child stepL) (after_child enterR.child stepR) (canL.next flowL writable) (canR.next flowR writable)
      (fun datum hit => included datum (List.mem_cons_of_mem _ hit)) afterCheck.2 init.2 legal.2
    have build (call : Invocation base) {first mid : Cpu} {enterEvents : List Event}
        (front : Dispatch call first site offset enterEvents)
        (step : ChildResult call (entered call.cpu first site offset) mid site nested)
        (flowDone : Step (read (layout call.cpu)) site first.mem mid.mem)
        {out : Cpu} {events : List Event} (back : StagesResult call mid out rest events) :
        StagesResult call first out ((site, offset) :: rest) (enterEvents ++ (nested ++ events)) :=
      ⟨front.path.append (step.path.append back.path), .cons flowDone back.flow, back.cursor,
        fun p nc nw no => (back.outside p nc nw no).trans ((child_outside call step writable p nc nw no).trans
          (call_outside front p nc))⟩
    refine ⟨x, y, frontL ++ (nested ++ suffix), ?_, build c enterL stepL flowL restL, ?_⟩
    · rw [List.length_append, List.length_append, enterL.event_count]
      simp only [stageBudget, List.map_cons, List.sum_cons] at sizeTail ⊢
      omega
    · rw [frontEq]
      exact build d enterR stepR flowR restR

end Crypto.BlsG2Affine.X86_64
