import Proofs.BlsKeyValidatePoint.RISCVDispatch

set_option maxRecDepth 23000

namespace Crypto.BlsKeyValidatePoint.RISCV64

open Crypto.RISCV64 (CPU Addr Access MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort (Machine ScalarBoard StateAgrees)
open Crypto.Baseline (BorrowScope Region)
open Crypto.BlsG1Uncompress.RISCV64 (SamePublic callerBytes readPoint)
open Crypto.BlsFp12Conjugate (slice slices_disjoint slice_inside)
open Crypto.BlsG1InSubgroup.RISCV64 (RunInput RunOutput boolWord resultRegion)
open EthLib.Cryptography.Bls (Fp G1)

theorem subgroup_inclusion {base : Addr} {initial before s : CPU}
    (h : Resources base initial) (enter : SubgroupEntered base initial before s)
    (sp : before.reg 2#5 = initial.reg 2#5 - 272#64) :
    (∀ p, (BlsG1InSubgroup.RISCV64.scopeAt (subgroupBase base) s).protected p → (scopeAt base initial).protected p) ∧
    (∀ p, (BlsG1InSubgroup.RISCV64.scopeAt (subgroupBase base) s).exclusive p → (scopeAt base initial).exclusive p) :=
  subgroup_protected h.memory sp enter (fun _ => .inl) (fun _ hit => .inr (.inr (.inl hit)))

theorem subgroup_work_limit {base : Addr} {initial before s : CPU}
    (h : CallerMemory initial) (enter : SubgroupEntered base initial before s)
    (sp : before.reg 2#5 = initial.reg 2#5 - 272#64) (p : Addr)
    (hit : (BlsG1InSubgroup.RISCV64.scopeAt (subgroupBase base) s).exclusive p) :
    (fullStack initial).Contains p ∧ ¬(savedSlot initial).Contains p ∧ ¬(pointSlot initial).Contains p := by
  have valid := full_stack_valid h
  obtain ⟨stk,_,flag⟩ := subgroup_regions sp enter
  rcases hit with stack | result
  · change (BlsG1InSubgroup.RISCV64.fullStack s).Contains p at stack
    rw [stk] at stack
    exact ⟨slice_inside _ 0 2496 valid (by change 2496 ≤ 2768; decide) (by decide) p stack,
      fun hit => slices_disjoint _ 0 2496 2656 104 valid (by decide) (by change 2760 ≤ 2768; decide)
        (by decide) (by decide) p ⟨stack,hit⟩,
      fun hit => slices_disjoint _ 0 2496 2496 144 valid (by decide) (by change 2640 ≤ 2768; decide)
        (by decide) (by decide) p ⟨stack,hit⟩⟩
  · change (resultRegion s).Contains p at result
    rw [flag] at result
    exact ⟨slice_inside _ 2640 8 valid (by change 2648 ≤ 2768; decide) (by decide) p result,
      fun hit => slices_disjoint _ 2640 8 2656 104 valid (by decide) (by change 2760 ≤ 2768; decide)
        (by decide) (by decide) p ⟨result,hit⟩,
      fun hit => slices_disjoint _ 2496 144 2640 8 valid (by decide) (by change 2648 ≤ 2768; decide)
        (by decide) (by decide) p ⟨hit,result⟩⟩

structure SubgroupExit (base : Addr) (initial out : CPU) (point : BlsG1Neg.Point) : Prop where
  pending : Pending base initial out
  pc : out.pc = base + 76#64
  flag : out.mem.read64 (out.reg 2#5 + 144#64) = boolWord (BlsG1InSubgroup.reference point)
  scratch : readPoint out.mem (pointSlot initial).base = point

theorem subgroup_exit {base : Addr} {initial before s t : CPU}
    {env : MemorySchedule (scopeAt base initial).protected}
    {tick : Nat} {m n : Machine} {events : List (List Access)} {point : BlsG1Neg.Point}
    (h : Resources base initial) (enter : SubgroupEntered base initial before s)
    (sp : before.reg 2#5 = initial.reg 2#5 - 272#64)
    (pending : Pending base initial s) (pointValue : readPoint s.mem (pointSlot initial).base = point)
    (native : NativeRun env tick m s events n t)
    (view : StateAgrees n t) (system : Crypto.RISCV64.SailPort.SystemRegistersAgree m n)
    (done : RunOutput (subgroupBase base) s t (BlsG1Double.decode point))
    (owned : ∀ e ∈ events, ∀ a ∈ e, Crypto.Baseline.CallAccess
      (BlsG1InSubgroup.RISCV64.scopeAt (subgroupBase base) s) (memoryEvent a)) :
    Path (scopeAt base initial) env tick m s events n t ∧ SubgroupExit base initial t point := by
  have included := subgroup_inclusion h enter sp
  have limit (p : Addr) (e : List Access) (he : e ∈ events) (a : Access) (ha : a ∈ e)
      (write : (memoryEvent a).writes p) :
      (fullStack initial).Contains p ∧ ¬(savedSlot initial).Contains p ∧ ¬(pointSlot initial).Contains p :=
    subgroup_work_limit h.memory enter sp p ((owned e he a ha).2.1 p write)
  have keep (p : Addr) (held : (scopeAt base initial).protected p)
      (outside : ¬ (fullStack initial).Contains p ∨ (savedSlot initial).Contains p) :
      t.mem.cells p = s.mem.cells p :=
    native.frame p held (fun e he a ha wr =>
      let bound := limit p e he a ha wr
      outside.elim (fun no => no bound.1) bound.2.1)
  have dst : t.reg 18#5 = s.reg 18#5 := done.saved ⟨3,18#5⟩ (by decide +kernel)
  have next := pending.advance h.memory done.stack dst done.gp done.tp keep
  refine ⟨⟨native,view,system,fun e he a ha => lifted_access included.1 included.2 (owned e he a ha)⟩,
    ⟨next,done.returnPC.trans enter.link,?_,?_⟩⟩
  · have address : t.reg 2#5 + 144#64 = s.reg 11#5 := by
      rw [next.stack, enter.flag]
      unfold flagSlot slice fullStack
      dsimp only
      bv_omega
    rw [address]
    exact done.result
  · refine (same_point_cells (point_slot_valid h.memory) ?_).trans pointValue
    intro p hit
    exact native.frame p (.inr (.inl (point_slot_inside h.memory hit)))
      (fun e he a ha wr => (limit p e he a ha wr).2.2 hit)

theorem retire_actual_subgroup_pair {base : Addr} {s t a b u v : CPU}
    {envS : MemorySchedule (scopeAt base s).protected} {envT : MemorySchedule (scopeAt base t).protected}
    {tick : Nat} {m n : Machine} {point : BlsG1Neg.Point}
    (hS : Resources base s) (hT : Resources base t) (sameInput : SamePublic s t)
    (entryS : SubgroupEntered base s a u) (entryT : SubgroupEntered base t b v)
    (stackS : a.reg 2#5 = s.reg 2#5 - 272#64) (stackT : b.reg 2#5 = t.reg 2#5 - 272#64)
    (pendingS : Pending base s u) (pendingT : Pending base t v)
    (pointS : readPoint u.mem (pointSlot s).base = point) (pointT : readPoint v.mem (pointSlot t).base = point)
    (argsS : RunInput (subgroupBase base) u (restrictSchedule envS (subgroup_inclusion hS entryS stackS).1)
      m (BlsG1Double.decode point))
    (argsT : RunInput (subgroupBase base) v (restrictSchedule envT (subgroup_inclusion hT entryT stackT).1)
      n (BlsG1Double.decode point)) :
    ∃ events mOut nOut uOut vOut,
      events.length = BlsG1InSubgroup.RISCV64.callCount ∧
      Path (scopeAt base s) envS tick m u events mOut uOut ∧
      Path (scopeAt base t) envT tick n v events nOut vOut ∧
      SubgroupExit base s uOut point ∧ SubgroupExit base t vOut point := by
  have same : BlsG1InSubgroup.RISCV64.SamePublic u v := ⟨by rw [pendingS.stack,pendingT.stack,sameInput.stack],
    by rw [entryS.point,entryT.point]; simp only [pointSlot,slice,fullStack,sameInput.stack],
    by rw [entryS.flag,entryT.flag]; simp only [flagSlot,slice,fullStack,sameInput.stack],
    entryS.link.trans entryT.link.symm⟩
  obtain ⟨events,mOut,nOut,uOut,vOut,runS,runT,viewS,viewT,sysS,sysT,outS,outT,count,ownedS,ownedT⟩ :=
    BlsG1InSubgroup.RISCV64.retire_decode_pair (tick := tick) argsS argsT same
  obtain ⟨pathS,readyS⟩ := subgroup_exit hS entryS stackS pendingS pointS
    (NativeRun.of_subgroup runS) viewS sysS outS ownedS
  obtain ⟨pathT,readyT⟩ := subgroup_exit hT entryT stackT pendingT pointT
    (NativeRun.of_subgroup runT) viewT sysT outT ownedT
  exact ⟨events,mOut,nOut,uOut,vOut,count,pathS,pathT,readyS,readyT⟩

end Crypto.BlsKeyValidatePoint.RISCV64
