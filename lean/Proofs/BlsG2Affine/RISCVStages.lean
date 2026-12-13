import Proofs.BlsG2Affine.Canonical
import Proofs.BlsG2Affine.RISCVInverseStage
import Proofs.BlsG2Affine.RISCVEntry

namespace Crypto.BlsG2Affine.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.AES128CTR.RISCV64 (Op observations runDecoded run_keeps_register observations_length run_append)
open Crypto.P256.ModAdd.RISCV64 (sizedPhaseChecked publicPath sized_phase_public)
open Crypto.BlsFp6Mul (reduced)

def supported (site : Site) : Bool :=
  decide (site.output.buffer ≠ .input) &&
    (decide (site.operation.firstInput.buffer ≠ .output) &&
     site.operation.secondInput.all (fun a => decide (a.buffer ≠ .output)) &&
     (match site.operation with
      | .inverse _ => site == inverseSite
      | _ => true))

theorem supported_writable {site : Site} (h : supported site = true) :
    site.output.buffer ≠ .input := by
  rw [supported, Bool.and_eq_true] at h
  exact of_decide_eq_true h.1

structure Ready (l : Layout) (m : Arm64.Memory) (site : Site) : Prop where
  first : reduced (read l m site.operation.firstInput)
  second : ∀ b, site.operation.secondInput = some b → reduced (read l m b)

theorem Ready.from_memory {l : Layout} {m : Arm64.Memory} {written : List Operand} {site : Site}
    (values : ReducedMemory (read l) m written)
    (first : site.operation.firstInput.initialized written = true)
    (second : site.operation.secondInput.all (Operand.initialized written) = true) :
    Ready l m site :=
  ⟨values.ready site.operation.firstInput first, fun b present =>
    values.ready b (by simpa only [present, Option.all_some] using second)⟩

def ChildPair (bound : Operation → Nat) : Prop :=
  ∀ {base : Addr} (c d : Invocation base) (site : Site) {off : Nat} {s t : CPU},
    Entered c.cpu s site off → Entered d.cpu t site off → Context c s → Context d t →
    Ready (layout c.cpu) s.mem site → Ready (layout d.cpu) t.mem site →
    c.cpu.pc = d.cpu.pc → layout c.cpu = layout d.cpu → (site, off) ∈ stages → supported site = true → off % 2 = 0 →
    ∃ outL outR trace, trace.length ≤ bound site.operation ∧
      ChildResult c s outL site trace ∧ ChildResult d t outR site trace

private theorem all_dispatch_checked :
    stages.all (fun (site, off) =>
      sizedPhaseChecked 0 [] [] (codes site off) && publicPath (codes site off)) = true := by
  decide +kernel

private theorem dispatch_trace {site : Site} {off : Nat} (member : (site, off) ∈ stages)
    {s t : CPU} (pc : s.pc = t.pc) : observations (codes site off) s = observations (codes site off) t := by
  have h := List.all_eq_true.mp all_dispatch_checked (site, off) member
  change (sizedPhaseChecked 0 [] [] (codes site off) && publicPath (codes site off)) = true at h
  rw [Bool.and_eq_true] at h
  exact sized_phase_public h.1 h.2 pc (by intro r h; change r ∈ ([] : List Reg) at h; simp at h)

private theorem address_target (reg src : Reg) (offset : Nat) :
    (Crypto.BlsFp6Mul.RISCV64.address reg src offset).registerTarget = some reg := by
  unfold Crypto.BlsFp6Mul.RISCV64.address
  split <;> rfl

private theorem call_target (site : Site) (offset : Nat) :
    (call site offset).registerTarget = some 1#5 := rfl

private theorem dispatch_keeps (site : Site) (off : Nat) (s : CPU) :
    Kept s (entered site off s) := by
  intro r held
  have safe : ∀ reg : Reg, reg ∈ AbiRegs → reg ≠ 1 ∧ reg ≠ 10 ∧ reg ≠ 11 ∧ reg ≠ 12 := by decide +kernel
  obtain ⟨jump, a, b, d⟩ := safe r held
  have run : runDecoded (codes site off) s = entered site off s := by
    rw [codes, run_append]
    rfl
  rw [← run]
  apply run_keeps_register
  intro instruction hit
  rcases site with ⟨i, op⟩
  cases op <;>
    simp only [codes, arguments, Site.nativeArguments, List.zip_cons_cons, List.zip_nil_right,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hit
  all_goals
    rcases hit with rfl | rfl | rest
    · rw [address_target]
      exact fun eq => a (Option.some.inj eq).symm
    · rw [address_target]
      exact fun eq => b (Option.some.inj eq).symm
    · first
      | subst instruction
        rw [call_target]
        exact fun eq => jump (Option.some.inj eq).symm
      | rcases rest with rfl | rfl
        · rw [address_target]
          exact fun eq => d (Option.some.inj eq).symm
        · rw [call_target]
          exact fun eq => jump (Option.some.inj eq).symm

structure Cursor {base : Addr} (c : Invocation base) (now : CPU) (offset : Nat) : Prop where
  pc : now.pc = c.cpu.pc + BitVec.ofNat 64 offset
  pointers : Pointers c.cpu now
  ctx : Context c now

def stageBudget (bound : Operation → Nat) (sites : List (Site × Nat)) : Nat :=
  (sites.map (fun stage => (codes stage.1 stage.2).length + bound stage.1.operation)).sum

structure StagesResult {base : Addr} (c : Invocation base) (first last : CPU)
    (sites : List (Site × Nat)) (events : List (List Access)) : Prop where
  path : Native c first events last
  flow : Flow (read (layout c.cpu)) (sites.map Prod.fst) first.mem last.mem
  cursor : Cursor c last 132
  keeps : Kept first last
  outside : ∀ p, ¬(layout c.cpu).child.Contains p → ¬((layout c.cpu).region .temporary).Contains p →
    ¬(outputArea c.cpu).Contains p → last.mem.cells p = first.mem.cells p

theorem confirmed_plan :
    stages.all (fun datum => supported datum.1 && decide (datum.2 % 2 = 0)) = true := by
  decide +kernel

private theorem after_child {base : Addr} {c : Invocation base} {s t : CPU} {site : Site}
    {off : Nat} {events : List (List Access)}
    (entry : Entered c.cpu s site off) (child : ChildResult c s t site events) :
    Cursor c t (off + 4 + afterBytes site) :=
  ⟨by simp only [child.returns, entry.link, BitVec.ofNat_add, BitVec.add_assoc],
    ⟨(child.kept 18 (by decide)).trans entry.pointers.input,
      (child.kept 9 (by decide)).trans entry.pointers.output,
      child.stack.trans entry.pointers.work⟩, child.context⟩

private theorem child_outside {base : Addr} (c : Invocation base) {s t : CPU} {site : Site}
    {events : List (List Access)} (child : ChildResult c s t site events)
    (writable : site.output.buffer ≠ .input)
    (p : Addr) (noChild : ¬(layout c.cpu).child.Contains p) (noWork : ¬((layout c.cpu).region .temporary).Contains p)
    (noOutput : ¬(outputArea c.cpu).Contains p) : t.mem.cells p = s.mem.cells p := by
  have away (op : Operand) (notInput : op.buffer ≠ .input) : ¬(op.area (layout c.cpu)).Contains p := by
    intro hit
    have owns := Operand.inside (valid_layout c) hit
    cases order : op.buffer
    · exact notInput order
    · exact noWork (order ▸ owns)
    · exact noOutput (by simpa only [outputArea, order] using owns)
  exact child.outside p noChild (away _ writable) (away _ (site.destination_noninput writable))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 7500000 in
theorem stages_pair (bound : Operation → Nat) (exactChild : ChildPair bound)
    {base : Addr} (c d : Invocation base) (sameLayout : layout c.cpu = layout d.cpu)
    (sites : List (Site × Nat)) (start : Nat) {s t : CPU} (written : List Operand)
    (left : Cursor c s start) (right : Cursor d t start)
    (canL : ReducedMemory (read (layout c.cpu)) s.mem written)
    (canR : ReducedMemory (read (layout d.cpu)) t.mem written)
    (included : ∀ datum ∈ sites, datum ∈ stages)
    (checked : checkStages start sites = true)
    (init : initialized written (sites.map Prod.fst) = true)
    (legal : sites.all (fun stage => supported stage.1 && decide (stage.2 % 2 = 0)) = true) :
    ∃ outL outR events, events.length ≤ stageBudget bound sites ∧
      StagesResult c s outL sites events ∧ StagesResult d t outR sites events := by
  have samePC := c.pc.trans d.pc.symm
  induction sites generalizing start s t written with
  | nil =>
    have stop : start = 132 := beq_iff_eq.mp checked
    subst start
    exact ⟨s, t, [], Nat.zero_le _, ⟨.nil _, .nil _, left, fun _ _ => rfl, fun _ _ _ _ => rfl⟩,
      ⟨.nil _, .nil _, right, fun _ _ => rfl, fun _ _ _ _ => rfl⟩⟩
  | cons pair rest ih =>
    rcases pair with ⟨site, offset⟩
    have afterCheck := checked
    simp only [checkStages, Bool.and_eq_true] at afterCheck
    simp only [List.map_cons, initialized, Bool.and_eq_true] at init
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at legal
    have enterL := dispatch c left.ctx left.pointers left.pc checked
    have enterR := dispatch d right.ctx right.pointers right.pc checked
    have member := included (site, offset) List.mem_cons_self
    have pathEq := dispatch_trace member
      (left.pc.trans ((congrArg (fun p => p + BitVec.ofNat 64 start) samePC).trans right.pc.symm))
    have inputL : Ready (layout c.cpu) (entered site offset s).mem site :=
      enterL.memory.symm ▸ Ready.from_memory canL init.1.1 init.1.2
    have inputR : Ready (layout d.cpu) (entered site offset t).mem site :=
      enterR.memory.symm ▸ Ready.from_memory canR init.1.1 init.1.2
    obtain ⟨u, v, nested, size, stepL, stepR⟩ := exactChild c d site enterL.args enterR.args
      (left.ctx.advance enterL.trace) (right.ctx.advance enterR.trace) inputL inputR
      samePC sameLayout member legal.1.1 legal.1.2
    have writable := supported_writable legal.1.1
    have flowL : Step (read (layout c.cpu)) site s.mem u.mem := enterL.memory ▸ stepL.step
    have flowR : Step (read (layout d.cpu)) site t.mem v.mem := enterR.memory ▸ stepR.step
    obtain ⟨x, y, suffix, sizeTail, restL, restR⟩ := ih (offset + 4 + afterBytes site) (site.output :: written)
      (after_child enterL.args stepL) (after_child enterR.args stepR) (canL.next flowL writable) (canR.next flowR writable)
      (fun datum hit => included datum (List.mem_cons_of_mem _ hit)) afterCheck.2 init.2 legal.2
    have build (call : Invocation base) {first mid : CPU} {events : List (List Access)}
        (old : Cursor call first start)
        (front : Dispatch call.cpu first site offset)
        (step : ChildResult call (entered site offset first) mid site nested)
        (flow : Step (read (layout call.cpu)) site first.mem mid.mem)
        {out : CPU} (back : StagesResult call mid out rest events) :
        StagesResult call first out ((site, offset) :: rest) (observations (codes site offset) first ++ (nested ++ events)) :=
      ⟨.append (.segment (i := .wrapper) old.ctx (by intro _ h; cases h) front.trace) (.append step.path back.path),
        .cons flow back.flow, back.cursor,
        fun r held => (back.keeps r held).trans ((step.kept r held).trans (dispatch_keeps site offset first r held)),
        fun p nc nw no => (back.outside p nc nw no).trans ((child_outside call step writable p nc nw no).trans
          (congrArg (fun m : Arm64.Memory => m.cells p) front.memory))⟩
    refine ⟨x, y, observations (codes site offset) s ++ (nested ++ suffix), ?_, ?_, ?_⟩
    · simp only [stageBudget, List.map_cons, List.sum_cons, List.length_append, observations_length] at sizeTail ⊢
      omega
    · exact build c left enterL stepL flowL restL
    · rw [pathEq]
      exact build d right enterR stepR flowR restR

end Crypto.BlsG2Affine.RISCV64
