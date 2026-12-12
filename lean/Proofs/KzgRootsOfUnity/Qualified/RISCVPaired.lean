import Proofs.KzgRootsOfUnity.Qualified.RISCVPairedLoop
import Proofs.KzgRootsOfUnity.Qualified.RISCVSchedule
import Proofs.KzgFrPow.RISCVPublic

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

namespace Crypto.Kzg.RootsOfUnity.Qualified.RISCV64

open Crypto.RISCV64 (Addr CPU Access Reg)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrPow (ExponentWords)
open Crypto.Kzg.FrPow.RISCV64 (epilogue restoreLoads allocation saved loadWord)

theorem conversion_paired {base : Addr} {s t u v x y : CPU} {order : Nat}
    (pa : Prepared base s u order) (pb : Prepared base t v order)
    (a : Converted base s u x) (b : Converted base t v y)
    (stack : s.reg 2#5 = t.reg 2#5) (dest : s.reg 11#5 = t.reg 11#5) :
    ∃ events, LinkedReplay base u events x ∧ LinkedReplay base v events y := by
  obtain ⟨left, m, n, o, rfl, lp, lr⟩ := a.nativeTrace
  obtain ⟨right, i, j, k, rfl, rp, rr⟩ := b.nativeTrace
  have localSP : locals s = locals t := congrArg (· - 192#64) stack
  have same : Crypto.Kzg.FrFromU64.RISCV64.SamePublic left right :=
    ⟨pa.stack.trans (localSP.trans pb.stack.symm), pa.dest.trans (dest.trans pb.dest.symm),
      pa.source.trans ((congrArg (· + 64#64) localSP).trans pb.source.symm), pa.link.trans pb.link.symm⟩
  rw [← Crypto.Kzg.FrFromU64.RISCV64.same_trace same lp rp] at rr
  exact ⟨_, lr, rr⟩

theorem power_edge_public {s t : CPU} (pos : s.pc = t.pc) : observations powerCall s = observations powerCall t := by
  change [[Access.fetch s.pc 2], [.fetch (s.pc + 2#64) 2],
    [.fetch (s.pc + 2#64 + 2#64) 2], [.fetch (s.pc + 2#64 + 2#64 + 2#64) 4]] = _
  change _ = [[Access.fetch t.pc 2], [.fetch (t.pc + 2#64) 2],
    [.fetch (t.pc + 2#64 + 2#64) 2], [.fetch (t.pc + 2#64 + 2#64 + 2#64) 4]]
  rw [pos]

theorem power_events_public {base : Addr} {s t u v : CPU} {order : Nat}
    (a : ScopedInvocation base s order) (b : ScopedInvocation base t order)
    {left right : List (List Access)}
    (pathA : LinkedReplay base s left u) (pathB : LinkedReplay base t right v)
    (argsA : PowerArgs s u base order) (argsB : PowerArgs t v base order)
    (stack : s.reg 2#5 = t.reg 2#5) (dest : s.reg 11#5 = t.reg 11#5) :
    Crypto.Kzg.FrPow.RISCV64.serialEvents u = Crypto.Kzg.FrPow.RISCV64.serialEvents v := by
  obtain ⟨p, rfl⟩ := power_invocation a pathA argsA
  obtain ⟨q, rfl⟩ := power_invocation b pathB argsB
  have localSP : locals s = locals t := congrArg (· - 192#64) stack
  have eA := point_exponent argsA
  have eB := point_exponent argsB
  have exponent : Crypto.Kzg.FrPow.RISCV64.exponentAt p.cpu = Crypto.Kzg.FrPow.RISCV64.exponentAt q.cpu := by
    unfold Crypto.Kzg.FrPow.RISCV64.exponentAt
    apply congrArg ExponentWords.ofNat
    exact eA.trans eB.symm
  exact Crypto.Kzg.FrPow.RISCV64.serial_events_public
    ⟨argsA.stack.trans (localSP.trans argsB.stack.symm), argsA.input.trans (dest.trans argsB.input.symm),
      argsA.exponentPtr.trans (localSP.trans argsB.exponentPtr.symm),
      argsA.output.trans ((congrArg (· + 32#64) localSP).trans argsB.output.symm),
      argsA.link.trans argsB.link.symm, exponent⟩

private theorem restore_events (slots : List (Reg × Nat)) {s t : CPU}
    (safe : ∀ r ∈ slots, r.1 ≠ 2#5) (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observations ((restoreLoads 80 slots).map Op.core ++
      [scalar (.addi 2 2 (BitVec.ofNat 64 (allocation 80))) 2, scalar .ret 2]) s =
    observations ((restoreLoads 80 slots).map Op.core ++
      [scalar (.addi 2 2 (BitVec.ofNat 64 (allocation 80))) 2, scalar .ret 2]) t := by
  induction slots generalizing s t with
  | nil =>
    change [[Access.fetch s.pc 2], [.fetch (s.pc + 2#64) 2]] = [[.fetch t.pc 2], [.fetch (t.pc + 2#64) 2]]
    rw [pc]
  | cons h r ih =>
    let load := scalar (.load .double h.1 2 (BitVec.ofNat 64 (80 + 8 * h.2))) 2
    change ([Access.fetch s.pc 2, .read (s.reg 2#5 + BitVec.ofNat 64 (80 + 8 * h.2)) .double] ::
      observations ((restoreLoads 80 r).map Op.core ++ _) (load.step s)) =
      ([Access.fetch t.pc 2, .read (t.reg 2#5 + BitVec.ofNat 64 (80 + 8 * h.2)) .double] ::
      observations ((restoreLoads 80 r).map Op.core ++ _) (load.step t))
    have loc (q : CPU) : (load.step q).pc = q.pc + 2#64 := rfl
    have kept (q : CPU) : (load.step q).reg 2#5 = q.reg 2#5 :=
      load.keeps_register q _ (fun eq => safe h List.mem_cons_self (Option.some.inj eq))
    have rest := ih (s := load.step s) (t := load.step t)
      (fun r h => safe r (List.mem_cons_of_mem _ h))
      ((loc s).trans ((congrArg (· + 2#64) pc).trans (loc t).symm))
      ((kept s).trans (sp.trans (kept t).symm))
    rw [pc, sp, rest]

theorem finish_events_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observations exit s = observations exit t := by
  let clear := scalar (.addi 10 0 0) 2
  change [Access.fetch s.pc 2] :: observations ((epilogue 80).map Op.core) (clear.step s) =
    [Access.fetch t.pc 2] :: observations ((epilogue 80).map Op.core) (clear.step t)
  have p (q : CPU) : (clear.step q).pc = q.pc + 2#64 := rfl
  have keep (q : CPU) : (clear.step q).reg 2#5 = q.reg 2#5 :=
    clear.keeps_register q _ (by decide)
  have same := restore_events saved.zipIdx (by decide +kernel)
    ((p s).trans ((congrArg (· + 2#64) pc).trans (p t).symm)) ((keep s).trans (sp.trans (keep t).symm))
  rw [pc]
  exact congrArg (List.cons _) same

theorem paired_replay {base : Addr} {s t : CPU} {order : Nat}
    (a : ScopedInvocation base s order) (b : ScopedInvocation base t order)
    (stack : s.reg 2#5 = t.reg 2#5) (input : s.reg 10#5 = t.reg 10#5) (dest : s.reg 11#5 = t.reg 11#5) :
    ∃ u v events, LinkedReplay base s events u ∧ LinkedReplay base t events v := by
  obtain ⟨k, lo, hi, rfl⟩ := a.validOrder
  have two : 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) lo
  have fits : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide : 0 < 2) hi
  have localSP : locals s = locals t := congrArg (· - 192#64) stack
  obtain ⟨_, prepA, startA⟩ := prepare_exponent a lo hi
  obtain ⟨_, prepB, startB⟩ := prepare_exponent b lo hi
  have prepared : preparationEvents base s k = preparationEvents base t k := by
    unfold preparationEvents
    rw [entry_events_public (a.pc.trans b.pc.symm) stack input, localSP]
  rw [← prepared] at startB
  obtain ⟨_, convertedA⟩ := run_generator a prepA
  obtain ⟨_, convertedB⟩ := run_generator b prepB
  obtain ⟨_, convA, convB⟩ := conversion_paired prepA prepB convertedA convertedB stack dest
  obtain ⟨_, argsA, tableA, sizeA, sameA, ⟨_, budgetA, pathA⟩, edgeA⟩ := enter_power a prepA convertedA
  obtain ⟨_, argsB, tableB, sizeB, sameB, ⟨_, budgetB, pathB⟩, edgeB⟩ := enter_power b prepB convertedB
  rw [← power_edge_public (convertedA.pc.trans convertedB.pc.symm)] at edgeB
  have roots := power_events_public a b pathA pathB argsA argsB stack dest
  obtain ⟨_, powerA⟩ := run_power a pathA argsA tableA sizeA
  obtain ⟨_, powerB⟩ := run_power b pathB argsB tableB sizeB
  have powA := powerA.canonicalTrace
  have powB := powerB.canonicalTrace
  rw [← roots] at powB
  obtain ⟨_, pA, runA⟩ := powerA.trace
  obtain ⟨_, pB, runB⟩ := powerB.trace
  obtain ⟨_, firstA, visitA⟩ := first_value_segment a (by rw [List.length_append]; omega) (pathA.append runA) powerA two
  obtain ⟨_, firstB, visitB⟩ := first_value_segment b (by rw [List.length_append]; omega) (pathB.append runB) powerB two
  rw [← dest] at visitB
  have initialA := firstA.loop_start (first_saved a two prepA convertedA powerA firstA sameA)
  have initialB := firstB.loop_start (first_saved b two prepB convertedB powerB firstB sameB)
  obtain ⟨_, _, _, _, loopA, loopB, endA, endB⟩ :=
    paired_loop a b initialA initialB stack dest (by decide) (by omega) fits
  have retA := finish_path a.toInvocation endA
  have retB := finish_path b.toInvocation endB
  rw [← finish_events_public (endA.pc.trans endB.pc.symm)
    (endA.stack.trans (localSP.trans endB.stack.symm))] at retB
  exact ⟨_, _, _, (((((startA.append convA).append edgeA).append powA).append visitA).append loopA).append retA,
    (((((startB.append convB).append edgeB).append powB).append visitB).append loopB).append retB⟩

theorem verified_paired {base : Addr} {s t : CPU} {order : Nat}
    (a : Invocation base s order) (b : Invocation base t order)
    (envA : Environment base s order) (envB : Environment base t order)
    (stack : s.reg 2#5 = t.reg 2#5) (input : s.reg 10#5 = t.reg 10#5) (dest : s.reg 11#5 = t.reg 11#5) :
    ∃ u v events finalA finalB, SailRun envA.schedule 0 envA.machine s events finalA u ∧
      SailRun envB.schedule 0 envB.machine t events finalB v := by
  obtain ⟨_, _, events, left, right⟩ := paired_replay a.borrowed b.borrowed
    (by simpa only [Crypto.BlsFp6Mul.RISCV64.view_register] using stack)
    (by simpa only [Crypto.BlsFp6Mul.RISCV64.view_register] using input)
    (by simpa only [Crypto.BlsFp6Mul.RISCV64.view_register] using dest)
  obtain ⟨_, u, _, _, sa, _, _, rightsA⟩ := scheduled_owned a envA left
  obtain ⟨_, v, _, _, sb, _, _, rightsB⟩ := scheduled_owned b envB right
  obtain ⟨finalA, runA, _, _⟩ :=
    scheduled_transfer_preserves_system sa a.code envA.placement a.code_held envA.ram rightsA envA.board envA.initial
  obtain ⟨finalB, runB, _, _⟩ :=
    scheduled_transfer_preserves_system sb b.code envB.placement b.code_held envB.ram rightsB envB.board envB.initial
  exact ⟨u, v, events, finalA, finalB, runA, runB⟩

end Crypto.Kzg.RootsOfUnity.Qualified.RISCV64
