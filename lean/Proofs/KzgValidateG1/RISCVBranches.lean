import Proofs.KzgValidateG1.RISCVEntry

set_option maxRecDepth 22000
set_option maxHeartbeats 2800000

namespace Crypto.KzgValidateG1.RISCV64

open Crypto.RISCV64 (Addr CPU Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (CallAccess AccessEvent)
open Crypto.Poly1305.RISCV64 (savedBase)
open Crypto.BlsG1Uncompress.RISCV64 (callerBytes readPoint)
open Crypto.BlsKeyValidatePoint.RISCV64 (Path restrictSchedule native_agree_reg)
open Crypto.BlsKeyValidate.RISCV64 (shifted rejoin)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (words_agree)

structure CheckedRun (base : Addr) (s : CPU) (env : MemorySchedule (scopeAt base s).protected)
    (m : Machine) (es : List Event) (f : Machine) (t : CPU) : Prop where
  run : Execution env 0 m s es f t
  state : StateAgrees f t
  system : SystemRegistersAgree m f
  owned : ∀ e ∈ es, e.owned (scopeAt base s)
  value : Result base s t

theorem infinity_scheduled {base : Addr} {s t : CPU} {m n : Machine}
    {env : MemorySchedule (scopeAt base s).protected} (r : Resources base s)
    (front : WrapperPath (scopeAt base s) env 0 m s (routeTrace base s) n t)
    (atInfinity : Routed base s t) (yes : isInfinity (callerBytes s)) (board : ScalarBoard m) :
    ∃ f out, CheckedRun base s env m
      (routeTrace base s ++ infinityTrace base (s.reg 11#5) ++ restoreTrace base 198 (savedBase s)) f out := by
  have code := caller_code_frame (r := r) front
  have ready := ready_after r code front.run.grants
  have pc : t.pc = base + 108#64 := by rw [atInfinity.pc, if_pos yes]
  have lit : (readWords t.mem (oneBase base)).bytes = nativeOne := by
    rw [words_agree _ _ r.literalValid (fun p hit =>
      front.frame p (.inl (.inl (.inr hit))) (fun w => r.separated p w (.inl (.inr hit))))]
    exact r.literal
  obtain ⟨u,plan,next,statusOut,stable,point,outside⟩ :=
    infinity_plan r ready pc atInfinity.output lit
  let pos := routeTrace base s ++ infinityTrace base (s.reg 11#5)
  obtain ⟨k,v,leg,agree⟩ := run_plan (env := env) (tick := (routeTrace base s).length)
    plan (r.scheduleCode code) (BorrowAgreement.refl _ _) r.ram (board.of_system front.system) front.state
  have joined : WrapperPath (scopeAt base s) env 0 m s pos k v :=
    ⟨front.run.append (by simpa only [Nat.zero_add] using leg.run), leg.state,
      front.system.trans leg.system, by
        intro e he
        rcases List.mem_append.mp he with h | h
        · exact front.owned e h
        · exact leg.owned e h⟩
  have vPC := agree.pc.symm.trans next
  have vSP := (native_agree_reg agree _).trans (stable.stack.trans atInfinity.stack)
  have vGP := (native_agree_reg agree _).trans (stable.gp.trans atInfinity.gp)
  have vTP := (native_agree_reg agree _).trans (stable.tp.trans atInfinity.tp)
  have savedV : Saved s v := by
    intro p held
    have off : ¬(output s).Contains p := fun wrote => r.stackOutput p ⟨saved_inside r held,wrote⟩
    exact (agree.memory p (.inr (.inl (saved_inside r held)))).symm.trans
      ((outside p off).trans (atInfinity.saved p held))
  have ref : reference (callerBytes s) = some infinityPoint := by rw [reference_of_scan, if_pos yes]
  have ret : v.reg 10#5 = status (callerBytes s) := by
    change v.reg 10#5 = _
    rw [status, ref]
    exact (native_agree_reg agree _).trans statusOut
  have value (p) (accept : reference (callerBytes s) = some p) : readPoint v.mem (s.reg 11#5) = p := by
    have same := Option.some.inj (ref.symm.trans accept)
    exact (readPoint_eq r (fun p hit => (agree.memory p (.inr (.inr hit))).symm)).trans (point.trans same)
  have stableFrame p (hold : (scopeAt base s).protected p) (noStack : ¬(fullStack s).Contains p)
      (off : reference (callerBytes s) = none ∨ ¬(output s).Contains p) : v.mem.cells p = s.mem.cells p := by
    have disjoint : ¬(output s).Contains p := off.resolve_left (by rw [ref]; simp)
    exact (agree.memory p hold).symm.trans ((outside p disjoint).trans
      (front.frame p hold (fun w => w.elim noStack disjoint)))
  have codeV := caller_code_frame (r := r) joined
  have readyV := ready_after r codeV joined.run.grants
  obtain ⟨f,out,tail,result⟩ := finish_scheduled (env := env) (tick := pos.length) r
    (.inl rfl : 198 = 198 ∨ 198 = 236) vPC vSP savedV readyV codeV
    (board.of_system joined.system) joined.state vGP vTP ret value stableFrame
  refine ⟨f,out,⟨.wrapper (joined.run.append (by simpa only [Nat.zero_add] using tail.run)),
    tail.state, joined.system.trans tail.system, ?_, result⟩⟩
  intro e he
  rcases List.mem_append.mp he with before | after
  · exact joined.owned e before
  · exact tail.owned e after

private theorem observed_write {base : Addr} {i n : Nat} {xs : List Access} {a : AccessEvent} {p : Addr}
    (ha : a ∈ (observedAt base i n xs).accesses) (wrote : a.writes p) :
    ∃ access ∈ xs, (memoryEvent access).writes p := by
  obtain ⟨native, found, rfl⟩ := List.mem_map.mp ha
  rcases List.mem_cons.mp found with rfl | h
  · exact wrote.elim
  · exact ⟨native,h,wrote⟩

private theorem spill_writes_stack {base : Addr} {s : CPU} (r : Resources base s)
    (e : Event) (he : e ∈ spillTrace base (savedBase s)) (a : AccessEvent) (ha : a ∈ e.accesses)
    (p : Addr) (wrote : a.writes p) : (fullStack s).Contains p := by
  simp only [spillTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with (rfl | savedHit) | rfl | rfl
  · obtain ⟨x,h,_⟩ := observed_write ha wrote
    exact (List.not_mem_nil h).elim
  · obtain ⟨i,ins,rfl⟩ := List.mem_map.mp savedHit
    obtain ⟨x,h,write⟩ := observed_write ha wrote
    obtain rfl := List.mem_singleton.mp h
    have held q (owns : (saved s).Contains q) : (scopeAt base s).exclusive q := .inl (saved_inside r owns)
    have bound : 8 * i + 8 ≤ (saved s).bytes := by
      have := List.mem_range.mp ins
      change 8 * i + 8 ≤ 104
      omega
    have owns := owned_write (w := .double) (saved_valid r) held bound
    rw [saved_base] at owns
    obtain ⟨j,hj,whereAt⟩ := write
    change j < 8 at hj
    apply saved_inside r
    obtain rfl := whereAt.symm
    change (saved s).Contains (savedBase s + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j)
    rw [← saved_base, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact Crypto.ARM64.Imported.caller_region_contains_offset _ (saved_valid r) _ (by omega)
  · obtain ⟨x,h,_⟩ := observed_write ha wrote
    exact (List.not_mem_nil h).elim
  · obtain ⟨x,h,_⟩ := observed_write ha wrote
    exact (List.not_mem_nil h).elim

private theorem finite_prefix_no_output {base : Addr} {s : CPU} (r : Resources base s)
    (e : Event) (he : e ∈ routeTrace base s ++ callTrace base) (a : AccessEvent) (ha : a ∈ e.accesses)
    (p : Addr) (atOut : (output s).Contains p) (wrote : a.writes p) : False := by
  rcases List.mem_append.mp he with route | call
  · unfold routeTrace at route
    rcases List.mem_append.mp route with before | scanned
    · rcases List.mem_append.mp before with spill | header
      · exact r.stackOutput p ⟨spill_writes_stack r e spill a ha p wrote, atOut⟩
      · simp only [headTrace, List.mem_cons, List.not_mem_nil, or_false] at header
        rcases header with rfl | rfl | rfl
        · obtain ⟨x,h,write⟩ := observed_write ha wrote
          obtain rfl := List.mem_singleton.mp h
          exact write.elim
        · obtain ⟨x,h,_⟩ := observed_write ha wrote
          exact (List.not_mem_nil h).elim
        · obtain ⟨x,h,_⟩ := observed_write ha wrote
          exact (List.not_mem_nil h).elim
    · split at scanned
      next yes =>
        unfold tailTrace at scanned
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at scanned
        rcases scanned with (((rfl | rfl | rfl | rfl | rfl) | middle) | rfl)
        · obtain ⟨x,h,write⟩ := observed_write ha wrote
          obtain rfl := List.mem_singleton.mp h
          exact write.elim
        · simp only [Event.accesses, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl <;> exact wrote.elim
        · obtain ⟨x,h,_⟩ := observed_write ha wrote
          exact (List.not_mem_nil h).elim
        · obtain ⟨x,h,write⟩ := observed_write ha wrote
          obtain rfl := List.mem_singleton.mp h
          exact write.elim
        · obtain ⟨x,h,_⟩ := observed_write ha wrote
          exact (List.not_mem_nil h).elim
        · obtain ⟨i,_,hit⟩ := List.mem_flatMap.mp middle
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
          rcases hit with rfl | rfl
          · obtain ⟨x,h,write⟩ := observed_write ha wrote
            obtain rfl := List.mem_singleton.mp h
            exact write.elim
          · obtain ⟨x,h,_⟩ := observed_write ha wrote
            exact (List.not_mem_nil h).elim
        · obtain ⟨x,h,_⟩ := observed_write ha wrote
          exact (List.not_mem_nil h).elim
      next no => exact (List.not_mem_nil scanned).elim
  · simp only [callTrace, List.mem_cons, List.not_mem_nil, or_false] at call
    rcases call with rfl | rfl | rfl <;>
      obtain ⟨x,h,_⟩ := observed_write ha wrote <;>
      exact (List.not_mem_nil h).elim

theorem finite_close {base : Addr} {s v u : CPU} {m k n : Machine}
    {env : MemorySchedule (scopeAt base s).protected} {es : List (List Access)}
    (r : Resources base s) (no : ¬isInfinity (callerBytes s)) (entry : Arrival base s v)
    (front : WrapperPath (scopeAt base s) env 0 m s (routeTrace base s ++ callTrace base) k v)
    (savedV : Saved s v) (gp : v.reg 3#5 = s.reg 3#5) (tp : v.reg 4#5 = s.reg 4#5)
    (child : Path (BlsKeyValidatePoint.RISCV64.scopeAt (pointBase base) v)
      (restrictSchedule (shifted env (routeTrace base s ++ callTrace base).length) (child_protected r entry))
      0 k v es n u)
    (result : BlsKeyValidatePoint.RISCV64.Result (pointBase base) v u)
    (board : ScalarBoard m) :
    ∃ f out, CheckedRun base s env m
      ((routeTrace base s ++ callTrace base) ++ es.map Event.baseline ++ restoreTrace base 236 (savedBase s)) f out := by
  let before := routeTrace base s ++ callTrace base
  have mid : Path (scopeAt base s) env before.length k v es n u := by
    simpa only [Nat.add_zero] using rejoin (child_exclusive r entry) child
  have shared p (hold : (scopeAt base s).shared p) : v.mem.cells p = s.mem.cells p :=
    front.frame p (.inl hold) (fun w => r.separated p w hold)
  have sameInput := child_input r entry shared
  have ref : reference (callerBytes s) = BlsKeyValidatePoint.reference (callerBytes v) := by
    rw [reference_of_scan, if_neg no, sameInput]
  have sp : u.reg 2#5 = savedBase s := result.stack.trans entry.stack
  have pc : u.pc = base + 236#64 := result.pc.trans entry.link
  have baseFrame p (hold : (scopeAt base s).protected p) (notWrite : ¬(scopeAt base s).exclusive p) :
      u.mem.cells p = s.mem.cells p :=
    (mid.frame p hold notWrite).trans (front.frame p hold notWrite)
  have saveU : Saved s u := by
    intro p held
    have hold : (scopeAt base s).protected p := .inr (.inl (saved_inside r held))
    have keep := mid.run.frame p hold (fun e he a ha wrote =>
      saved_child_disjoint r entry p held ((child.owned e he a ha).2.1 p wrote))
    exact keep.trans (savedV p held)
  have code p (inside : (wrapperArea base).Contains p) : u.mem.cells p = s.mem.cells p :=
    baseFrame p (.inl (.inl (.inl inside))) (fun w => r.separated p w (.inl (.inl inside)))
  have ready := ready_after r code (fun p hold =>
    let later := mid.run.grants p hold
    let first := front.run.grants p hold
    ⟨later.1.trans first.1, fun h => later.2 (first.2 h)⟩)
  have ret : u.reg 10#5 = status (callerBytes s) := by
    rw [status, ref, result.status]
    rfl
  have value p (good : reference (callerBytes s) = some p) : readPoint u.mem (s.reg 11#5) = p := by
    rw [ref] at good
    rw [← entry.target]
    exact result.point p good
  have frame p (hold : (scopeAt base s).protected p) (noStack : ¬(fullStack s).Contains p)
      (off : reference (callerBytes s) = none ∨ ¬(output s).Contains p) : u.mem.cells p = s.mem.cells p := by
    by_cases destination : (output s).Contains p
    · have bad := off.resolve_right (fun h => h destination)
      have childDst : (BlsKeyValidatePoint.RISCV64.callerOutput v).Contains p := (child_regions entry).2.2.symm ▸ destination
      have childStack : ¬(BlsKeyValidatePoint.RISCV64.fullStack v).Contains p := fun h =>
        have child : (BlsKeyValidatePoint.RISCV64.scopeAt (pointBase base) v).exclusive p := .inl h
        have full := child_exclusive r entry p child
        have stack := (child_regions entry).1
        noStack (BlsFp12Conjugate.slice_inside _ 0 2768 (stack_valid r) (by change 0 + 2768 ≤ 2880; decide) (by decide) p (stack ▸ h))
      have after := result.frame p (.inr (.inr childDst)) childStack (.inl (ref.symm.trans bad))
      have first := front.run.frame p hold (fun e he a ha write =>
        finite_prefix_no_output r e he a ha p destination write)
      exact after.trans first
    · exact baseFrame p hold (fun h => h.elim noStack destination)
  have boardU := (board.of_system front.system).of_system mid.system
  obtain ⟨f,out,tail,done⟩ := finish_scheduled (env := env) (tick := before.length + es.length) r
    (.inr rfl : 236 = 198 ∨ 236 = 236) pc sp saveU ready code boardU mid.state
    (result.gp.trans gp) (result.tp.trans tp) ret value frame
  refine ⟨f,out,⟨.called front.run (by simpa only [Nat.zero_add] using mid.run)
    (by simpa only [Nat.zero_add] using tail.run), tail.state, front.system.trans (mid.system.trans tail.system),
    ?_, done⟩⟩
  intro e member
  rcases List.mem_append.mp member with head | end'
  · rcases List.mem_append.mp head with begin | middle
    · exact front.owned e begin
    · obtain ⟨xs,hit,rfl⟩ := List.mem_map.mp middle
      intro a has
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp has
      exact mid.owned xs hit x hx
  · exact tail.owned e end'

end Crypto.KzgValidateG1.RISCV64
