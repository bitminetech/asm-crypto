import Proofs.KzgValidateG1.RISCVBranches

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000

namespace Crypto.KzgValidateG1.RISCV64

open Crypto.RISCV64 (Addr CPU MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.BlsG1Uncompress.RISCV64 (SamePublic callerBytes)
open Crypto.BlsKeyValidatePoint.RISCV64 (restrictSchedule NativeRun)
open Crypto.BlsKeyValidate.RISCV64 (shifted stationary rejoin_run)
open Crypto.Poly1305.RISCV64 (savedBase)
open Crypto.BlsG1Uncompress.ARM64 (readMemoryBytes)

theorem public_route {base : Addr} {s t : CPU} (same : SamePublic s t) :
    routeTrace base s = routeTrace base t := by
  have bytes := congrArg (fun v : Vector UInt8 48 => v[0]) same.bytes
  have first : s.mem.read8 (s.reg 10#5) = t.mem.read8 (t.reg 10#5) := by
    simpa only [callerBytes, readMemoryBytes, Vector.getElem_ofFn, BitVec.ofNat_eq_ofNat, BitVec.add_zero,
      ← UInt8.toBitVec_inj] using bytes
  have flag : firstIsFlag s ↔ firstIsFlag t := by
    unfold firstIsFlag
    rw [first]
  unfold routeTrace savedBase
  by_cases h : firstIsFlag s
  · simp only [if_pos h, if_pos (flag.mp h), same.stack, same.input]
  · simp only [if_neg h, if_neg (fun ht => h (flag.mpr ht)), same.stack, same.input]

def instructionBound : Nat := BlsKeyValidatePoint.RISCV64.instructionBound + 180

theorem route_length (base : Addr) (s : CPU) : (routeTrace base s).length ≤ 35 := by
  have a : (spillTrace base (savedBase s)).length = 16 := by
    simp [spillTrace]
  have b : (headTrace base (s.reg 10#5)).length = 3 := rfl
  have c : (tailTrace base (s.reg 10#5)).length = 16 := rfl
  simp only [routeTrace, List.length_append, a, b]
  split <;> simp [c]

theorem infinity_length (base dst : Addr) : (infinityTrace base dst).length = 109 := rfl

theorem restore_length (base : Addr) (off : Nat) (stk : Addr) :
    (restoreTrace base off stk).length = 15 := by simp [restoreTrace]

theorem retire_pair {base : Addr} {s t : CPU} {m n : Machine}
    {envS : MemorySchedule (scopeAt base s).protected} {envT : MemorySchedule (scopeAt base t).protected}
    (pcS : s.pc = base) (pcT : t.pc = base) (rS : Resources base s) (rT : Resources base t)
    (same : SamePublic s t) (boardS : ScalarBoard m) (boardT : ScalarBoard n)
    (stateS : StateAgrees m s) (stateT : StateAgrees n t) :
    ∃ es f g u v, es.length ≤ instructionBound ∧
      CheckedRun base s envS m es f u ∧ CheckedRun base t envT n es g v := by
  obtain ⟨m₀,u₀,frontS,routedS⟩ := route_scheduled (env := envS) rS pcS boardS stateS
  obtain ⟨n₀,v₀,frontT,routedT⟩ := route_scheduled (env := envT) rT pcT boardT stateT
  have trace := public_route (base := base) same
  by_cases yes : isInfinity (callerBytes s)
  · have also : isInfinity (callerBytes t) := same.bytes ▸ yes
    obtain ⟨f,u,walkS⟩ := infinity_scheduled rS frontS routedS yes boardS
    obtain ⟨g,v,walkT⟩ := infinity_scheduled rT frontT routedT also boardT
    have eq : routeTrace base s ++ infinityTrace base (s.reg 11#5) ++ restoreTrace base 198 (savedBase s) =
        routeTrace base t ++ infinityTrace base (t.reg 11#5) ++ restoreTrace base 198 (savedBase t) := by
      rw [trace, same.output, savedBase, savedBase, same.stack]
    refine ⟨_, f,g,u,v,?_,walkS,eq.symm ▸ walkT⟩
    simp only [List.length_append, infinity_length, restore_length, instructionBound]
    have := route_length base s
    omega
  · have also : ¬isInfinity (callerBytes t) := same.bytes ▸ yes
    obtain ⟨m₁,u₁,firstS,atS,savedS,gpS,tpS⟩ :=
      entered_scheduled rS routedS frontS yes boardS
    obtain ⟨n₁,v₁,firstT,atT,savedT,gpT,tpT⟩ :=
      entered_scheduled rT routedT frontT also boardT
    have sharedS (p) (h : (scopeAt base s).shared p) : u₁.mem.cells p = s.mem.cells p :=
      firstS.frame p (.inl h) (fun w => rS.separated p w h)
    have sharedT (p) (h : (scopeAt base t).shared p) : v₁.mem.cells p = t.mem.cells p :=
      firstT.frame p (.inl h) (fun w => rT.separated p w h)
    have srcS := child_input rS atS sharedS
    have srcT := child_input rT atT sharedT
    have childSame : SamePublic u₁ v₁ := by
      refine ⟨?_, ?_, ?_, ?_, srcS.trans (same.bytes.trans srcT.symm)⟩
      · rw [atS.stack, atT.stack, same.stack]
      · rw [atS.input, atT.input, same.input]
      · rw [atS.target, atT.target, same.output]
      · rw [atS.link, atT.link]
    have childS := admit rS atS sharedS firstS.run.grants
    have childT := admit rT atT sharedT firstT.run.grants
    obtain ⟨middle,m₂,n₂,u₂,v₂,bound,childRunS,childRunT,resS,resT⟩ :=
      BlsKeyValidatePoint.RISCV64.retire_pair
        (envS := restrictSchedule (shifted envS (routeTrace base s ++ callTrace base).length) (child_protected rS atS))
        (envT := restrictSchedule (shifted envT (routeTrace base t ++ callTrace base).length) (child_protected rT atT))
        atS.pc atT.pc childS childT childSame
        (boardS.of_system firstS.system) (boardT.of_system firstT.system) firstS.state firstT.state
    obtain ⟨f,u,walkS⟩ := finite_close rS yes atS firstS savedS gpS tpS childRunS resS boardS
    obtain ⟨g,v,walkT⟩ := finite_close rT also atT firstT savedT gpT tpT childRunT resT boardT
    have eq : (routeTrace base s ++ callTrace base) ++ middle.map Event.baseline ++ restoreTrace base 236 (savedBase s) =
        (routeTrace base t ++ callTrace base) ++ middle.map Event.baseline ++ restoreTrace base 236 (savedBase t) := by
      rw [trace, savedBase, savedBase, same.stack]
    refine ⟨_,f,g,u,v,?_,walkS,eq.symm ▸ walkT⟩
    have count : (callTrace base).length = 3 := rfl
    simp only [List.length_append, List.length_map, restore_length, count, instructionBound]
    have := route_length base s
    omega

theorem WrapperRun.stationary_full {P : Addr → Prop} {tick : Nat} {m n : Machine} {s t : CPU} {es : List Event}
    (run : WrapperRun (stationary P) tick m s es n t) :
    WrapperRun (stationary (fun _ => True)) tick m s es n t := by
  induction run with
  | nil => exact .nil _ _ _
  | cons head _ ih =>
    exact .cons ⟨head.projected, head.observes, head.effect, head.related, head.system⟩ ih

theorem Execution.stationary_full {P : Addr → Prop} {tick : Nat} {m n : Machine} {s t : CPU} {es : List Event}
    (run : Execution (stationary P) tick m s es n t) :
    Execution (stationary (fun _ => True)) tick m s es n t := by
  cases run with
  | wrapper stages => exact .wrapper stages.stationary_full
  | called first child last =>
    have widened := rejoin_run (env := stationary (fun _ => True)) (offset := 0) (incl := fun _ (_ : P _) => trivial) child
    exact .called first.stationary_full (by simpa only [Nat.zero_add] using widened) last.stationary_full

theorem serial {base : Addr} {s : CPU} {m : Machine} (pc : s.pc = base)
    (r : Resources base s) (board : ScalarBoard m) (state : StateAgrees m s) :
    ∃ es f out, Execution (stationary (fun _ => True)) 0 m s es f out ∧
      StateAgrees f out ∧ SystemRegistersAgree m f ∧ es.length ≤ instructionBound ∧
      Result base s out ∧ ∀ p, ¬(scopeAt base s).exclusive p → out.mem.cells p = s.mem.cells p := by
  obtain ⟨es,f,_,out,_,bound,path,_⟩ := retire_pair (envS := stationary _) (envT := stationary _)
    pc pc r r ⟨rfl,rfl,rfl,rfl,rfl⟩ board board state state
  have complete := path.run.stationary_full
  exact ⟨es,f,out,complete,path.state,path.system,bound,path.value,
    fun p no => complete.frame p trivial (fun e he a ha w => no ((path.owned e he a ha).2.1 p w))⟩

#print axioms retire_pair
#print axioms serial

end Crypto.KzgValidateG1.RISCV64
